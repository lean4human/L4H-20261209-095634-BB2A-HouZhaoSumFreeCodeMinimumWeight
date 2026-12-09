import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.InformationTheory.Hamming
import Mathlib.Data.ENat.Lattice

open scoped BigOperators


abbrev HouZhaoSumFreeCode.V (K : Type) (n : ℕ) := Fin n → K

/-- A basis of directions parametrizes an affine plane without repetitions. -/
def HouZhaoSumFreeCode.SumFree (K : Type) [Field K] [Fintype K] {n : ℕ}
    (s : ℕ) (f : HouZhaoSumFreeCode.V K n → HouZhaoSumFreeCode.V K n) : Prop :=
  ∀ (a : HouZhaoSumFreeCode.V K n) (u : Fin s → HouZhaoSumFreeCode.V K n), LinearIndependent K u →
    (∑ c : Fin s → K, f (a + ∑ i, c i • u i)) ≠ 0

/-- The reduced monomials that span the Reed–Muller rows of (4.7). -/
abbrev HouZhaoSumFreeCode.Monomials (K : Type) [Fintype K] (n s : ℕ) :=
  {e : Fin n → Fin (Fintype.card K) //
    ∑ i, (e i).val ≤ s * (Fintype.card K - 1) - 1}

/-- Each point supplies a column, and each coordinate of the map supplies a row. -/
def HouZhaoSumFreeCode.parityMatrix (K : Type) [Field K] [Fintype K] (n s : ℕ)
    (f : HouZhaoSumFreeCode.V K n → HouZhaoSumFreeCode.V K n) : Matrix (HouZhaoSumFreeCode.Monomials K n s ⊕ Fin n) (HouZhaoSumFreeCode.V K n) K :=
  fun r x => match r with
  | .inl e => ∏ i, x i ^ (e.val i).val
  | .inr i => f x i

/-- The code in (4.7) is the kernel of this linear map. -/
def HouZhaoSumFreeCode.parityCheck (K : Type) [Field K] [Fintype K] (n s : ℕ)
    (f : HouZhaoSumFreeCode.V K n → HouZhaoSumFreeCode.V K n) :
    (HouZhaoSumFreeCode.V K n → K) →ₗ[K] ((HouZhaoSumFreeCode.Monomials K n s ⊕ Fin n) → K) :=
  (HouZhaoSumFreeCode.parityMatrix K n s f).mulVecLin

/-- The infimum of the Hamming weights of the nonzero kernel words. -/
noncomputable def HouZhaoSumFreeCode.minimumWeight (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (n s : ℕ) (f : HouZhaoSumFreeCode.V K n → HouZhaoSumFreeCode.V K n) : ℕ∞ :=
  sInf {d | ∃ w : HouZhaoSumFreeCode.V K n → K,
    w ≠ 0 ∧ HouZhaoSumFreeCode.parityCheck K n s f w = 0 ∧ (hammingNorm w : ℕ∞) = d}



/-- The minimum-weight question immediately after Theorem 4.6. -/
def wishpool_target_prop : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
    ∀ n s : ℕ, 2 ≤ n → 1 ≤ s → s ≤ n - 1 →
      ∀ f g : HouZhaoSumFreeCode.V K n → HouZhaoSumFreeCode.V K n, HouZhaoSumFreeCode.SumFree K s f → HouZhaoSumFreeCode.SumFree K s g →
        HouZhaoSumFreeCode.minimumWeight K n s f = HouZhaoSumFreeCode.minimumWeight K n s g
