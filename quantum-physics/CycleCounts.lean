import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The counts of components of the cyclic pullbacks, once expressed
as gcd-weighted cycle counts, uniquely determine all multiplicities. -/

namespace QuantumZeroPaths

open Finset

def weightedCount (N : ℕ) (c : ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ l ∈ Icc 1 N, Nat.gcd m l * c l

def multipleCount (N : ℕ) (c : ℕ → ℕ) (d : ℕ) : ℕ :=
  ∑ l ∈ (Icc 1 N).filter (d ∣ ·), c l

private theorem gcdExpansion {m : ℕ} (hm : m ≠ 0) (l : ℕ) :
    Nat.gcd m l = ∑ d ∈ m.divisors, if d ∣ l then d.totient else 0 := by
  rw [← Finset.sum_filter]
  have h : m.divisors.filter (· ∣ l) = (Nat.gcd m l).divisors := by
    ext d
    simp [Nat.mem_divisors, hm, Nat.dvd_gcd_iff,
      (Nat.gcd_pos_of_pos_left l (Nat.pos_of_ne_zero hm)).ne']
  rw [h, Nat.sum_totient]

theorem componentCountExpansion (N : ℕ) (c : ℕ → ℕ) {m : ℕ} (hm : m ≠ 0) :
    weightedCount N c m = ∑ d ∈ m.divisors, d.totient * multipleCount N c d := by
  unfold weightedCount multipleCount
  simp_rw [gcdExpansion hm, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  by_cases h : d ∣ l <;> simp [h]

theorem componentCounts_determine_cycles (N : ℕ) (a b : ℕ → ℕ)
    (hab : ∀ m ∈ Icc 1 N, weightedCount N a m = weightedCount N b m) :
    ∀ l ∈ Icc 1 N, a l = b l := by
  have hc (m : ℕ) : m ∈ Icc 1 N → multipleCount N a m = multipleCount N b m := by
    refine Nat.strong_induction_on m ?_
    intro m ih hm
    obtain ⟨hp, hn⟩ := Finset.mem_Icc.mp hm
    have hsum := hab m hm
    rw [componentCountExpansion N a (by omega : m ≠ 0),
        componentCountExpansion N b (by omega : m ≠ 0)] at hsum
    have hself := Nat.mem_divisors_self m (by omega)
    rw [← sum_erase_add _ _ hself, ← sum_erase_add _ (fun d => d.totient * multipleCount N b d) hself] at hsum
    have hrest : ∑ d ∈ m.divisors.erase m, d.totient * multipleCount N a d =
        ∑ d ∈ m.divisors.erase m, d.totient * multipleCount N b d := by
      apply sum_congr rfl
      intro d hd
      obtain ⟨hne, hdiv⟩ := Finset.mem_erase.mp hd
      have hdpos := Nat.pos_of_mem_divisors hdiv
      have hle := Nat.le_of_dvd hp (Nat.dvd_of_mem_divisors hdiv)
      rw [ih d (by omega) (Finset.mem_Icc.mpr (by omega))]
    rw [hrest] at hsum
    exact Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hp) (Nat.add_left_cancel hsum)
  intro l hl
  suffices backwards : ∀ k d, N - d = k → d ∈ Icc 1 N → a d = b d by
    exact backwards (N-l) l rfl hl
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ih d hdiff hd
  have hsum := hc d hd
  unfold multipleCount at hsum
  have hself : d ∈ (Icc 1 N).filter (d ∣ ·) := mem_filter.mpr ⟨hd, dvd_rfl⟩
  rw [← sum_erase_add _ a hself, ← sum_erase_add _ b hself] at hsum
  have hrest : ∑ j ∈ ((Icc 1 N).filter (d ∣ ·)).erase d, a j =
      ∑ j ∈ ((Icc 1 N).filter (d ∣ ·)).erase d, b j := by
    apply sum_congr rfl
    intro j hj
    obtain ⟨hne, hmem⟩ := mem_erase.mp hj
    obtain ⟨hbnd, hdvd⟩ := mem_filter.mp hmem
    obtain ⟨hp, hn⟩ := mem_Icc.mp hbnd
    have hle := Nat.le_of_dvd hp hdvd
    exact ih (N-j) (by omega) j rfl hbnd
  rw [hrest] at hsum
  exact Nat.add_left_cancel hsum

#print axioms componentCountExpansion
#print axioms componentCounts_determine_cycles

end QuantumZeroPaths
