import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Ring

/-! Compositeness, digit bounds and primitivity for the repeated-block family. -/
namespace RepeatedBlockFamily

private theorem geom (q : ℤ) (r : ℕ) :
    (q - 1) * (∑ j ∈ Finset.range r, q ^ j) = q ^ r - 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linear_combination ih

private theorem composite_of_scaled_factorization {m c u v : ℕ}
    (hm : 0 < m) (hu : m < u) (hv : m < v) (he : u * v = m * c) :
    ¬ c.Prime := by
  intro hp
  have hd : c ∣ u * v := he ▸ dvd_mul_left c m
  rcases hp.dvd_mul.mp hd with h | h
  · have hcu := Nat.le_of_dvd (by omega : 0 < u) h
    have hle := Nat.mul_le_mul_left m hcu
    have hlt := Nat.mul_lt_mul_of_pos_left hv (by omega : 0 < u)
    rw [he, Nat.mul_comm u m] at hlt
    omega
  · have hcv := Nat.le_of_dvd (by omega : 0 < v) h
    have hle := Nat.mul_le_mul_left m hcv
    have hlt := Nat.mul_lt_mul_of_pos_right hu (by omega : 0 < v)
    rw [he] at hlt
    omega

theorem all_repetitions_composite (x r : ℕ) (hx : 2 ≤ x) (hr : 1 ≤ r) :
    ¬ ((x ^ 3 + 2 * x) ^ 2 * (∑ j ∈ Finset.range r, (x ^ 6) ^ j) + 1).Prime := by
  let A := x ^ 3 + 2 * x
  let D := 2 * x ^ 2 + 1
  let t := (x ^ 3) ^ r
  have ht : x ^ 3 ≤ t := by
    simpa [t] using Nat.pow_le_pow_right (by positivity : 0 < x ^ 3) hr
  have hmin : x ^ 6 + D < A * x ^ 3 := by
    obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le hx
    dsimp [A, D]
    rw [hy]
    ring_nf
    omega
  have hbound := Nat.mul_le_mul_left A ht
  have hsub : D ≤ A * t := by omega
  have hm : 1 < x^6 := by
    obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le hx
    rw [hy]
    ring_nf
    omega
  apply composite_of_scaled_factorization (m := x^6-1) (u := A*t-D) (v := A*t+D)
  · omega
  · omega
  · omega
  · have hg := geom ((x : ℤ)^6) r
    have hpow : ((t : ℤ)^2) = ((x : ℤ)^6)^r := by
      simp only [t, Nat.cast_pow]
      rw [pow_two, ← mul_pow]
      congr 1
      ring
    zify [hsub, show 1 ≤ x^6 by omega]
    push_cast [A, D] at *
    linear_combination ((x : ℤ)^3+2*x)^2 * (hpow - hg)


/-- The base, block value and digit length used by the family. -/
def block (b k : ℕ) : ℕ := ((b ^ k) ^ 3 + 2 * b ^ k) ^ 2 / b

private theorem block_value (b k : ℕ) (hk : 1 ≤ k) :
    b * block b k = ((b ^ k) ^ 3 + 2 * b ^ k) ^ 2 := by
  have hb : b ∣ b ^ k := dvd_pow_self b (by omega)
  have hA : b ∣ (b ^ k) ^ 3 + 2 * b ^ k :=
    dvd_add (hb.trans (dvd_pow_self _ (by decide))) (dvd_mul_of_dvd_right hb 2)
  exact Nat.mul_div_cancel' (hA.trans (dvd_pow_self _ (by decide)))

/-- The leading digit is one, and some lower digit is nonzero. -/
theorem block_leading_one (b k : ℕ) (_hb : 2 ≤ b) (hk : 1 ≤ k) (hx : 3 ≤ b^k) :
    b ^ (6*k-1) < block b k ∧ block b k < 2 * b ^ (6*k-1) := by
  let x := b ^ k
  have hwidth : b ^ (6*k) = x^6 := by dsimp [x]; rw [← pow_mul, Nat.mul_comm k 6]
  have hvalue : b * block b k = (x^3+2*x)^2 := block_value b k hk
  have hcompare : x ^ 6 < (x^3+2*x)^2 ∧ (x^3+2*x)^2 < 2*x^6 := by
    change 3 ≤ x at hx
    obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le hx
    rw [hy]
    constructor <;> ring_nf <;> omega
  have hshift : b * b^(6*k-1) = b^(6*k) := by
    rw [← pow_succ', show 6*k-1+1=6*k by omega]
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a := b)
    rw [hshift, hvalue, hwidth]
    exact hcompare.1
  · apply Nat.lt_of_mul_lt_mul_left (a := b)
    rw [hvalue, Nat.mul_left_comm b 2, hshift, hwidth]
    exact hcompare.2

/-- These bounds characterize the number of base-b digits without a string API. -/
theorem block_width (b k : ℕ) (hb : 2 ≤ b) (hk : 2 ≤ k) :
    b ^ (6 * k - 1) ≤ block b k ∧ block b k < b ^ (6 * k) := by
  have hx : 3 ≤ b^k := by
    calc
      3 ≤ 2 ^ 2 := by decide
      _ ≤ b ^ 2 := Nat.pow_le_pow_left hb _
      _ ≤ b ^ k := Nat.pow_le_pow_right (by omega) hk
  have h := block_leading_one b k hb (by omega) hx
  refine ⟨h.1.le, h.2.trans_le ?_⟩
  calc
    2 * b^(6*k-1) ≤ b*b^(6*k-1) := Nat.mul_le_mul_right _ hb
    _ = b^(6*k) := by rw [← pow_succ', show 6*k-1+1=6*k by omega]

/-- Every repetition of the stated 6k-digit block followed by 1 is composite. -/
theorem base_candidates_composite (b k r : ℕ) (hb : 2 ≤ b) (hk : 1 ≤ k) (hr : 1 ≤ r) :
    ¬ (b * block b k * (∑ j ∈ Finset.range r, (b^(6*k))^j) + 1).Prime := by
  have hx : 2 ≤ b^k := hb.trans (by
    simpa using (Nat.pow_le_pow_right (by omega : 0 < b) (by omega : 1 ≤ k)))
  rw [block_value b k (by omega), Nat.mul_comm 6 k, pow_mul]
  exact all_repetitions_composite (b^k) r hx hr

/-- A positive word of width d repeated r times has the following arithmetic value. -/
def repeatedWord (b d r m : ℕ) : ℕ :=
  m * ∑ j ∈ Finset.range r, (b ^ d) ^ j

private lemma word_remainder (b d r m : ℕ) (hr : 0 < r) (hm : m < b^d) :
    repeatedWord b d r m % b^d = m := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  simp only [repeatedWord, Finset.sum_range_succ', pow_succ', pow_zero]
  rw [← Finset.mul_sum]
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm m, Nat.add_comm]
  simp [Nat.mod_eq_of_lt hm]

private lemma cannot_repeat_twice (x : ℕ) (hx : 3 ≤ x) :
    ¬ (x^3+1) ∣ (x^3+2*x)^2 := by
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hx
  let x := 3+y
  change ¬ (x^3+1) ∣ (x^3+2*x)^2
  have he : (x^3+2*x)^2 = (x^3+1)*(x^3+4*x-1)+(2*x-1)^2 := by
    dsimp [x]
    rw [show (3+y)^3+4*(3+y)-1=(3+y)^3+11+4*y by omega,
      show 2*(3+y)-1=5+2*y by omega]
    ring
  rw [he, ← Nat.dvd_add_iff_right (dvd_mul_right (x^3+1) _)]
  have hpoly : (2*x-1)^2 < x^3+1 := by
    dsimp [x]
    rw [show 2*(3+y)-1=5+2*y by omega]
    ring_nf
    omega
  intro hd
  have hpos : 0 < (2*x-1)^2 := by dsimp [x]; exact pow_pos (by omega) _
  exact (not_lt_of_ge (Nat.le_of_dvd hpos hd)) hpoly

private lemma cannot_repeat_three_times (x : ℕ) (hx : 3 ≤ x) :
    ¬ (x^4+x^2+1) ∣ (x^3+2*x)^2 := by
  intro hd
  have hmul : (x^3+2*x)^2 + 3 = (x^4+x^2+1)*(x^2+3) := by ring
  have hthree : (x^4+x^2+1) ∣ 3 := (Nat.dvd_add_iff_right hd).mpr
    (hmul ▸ dvd_mul_right _ _)
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hx
  have := Nat.le_of_dvd (by decide : 0 < 3) hthree
  ring_nf at this
  omega

/-- No positive shorter word of the indicated width can repeat to give the block.
The hypotheses cover every base b≥2 and k≥2, and every b≥3 for k=1. -/
theorem block_primitive (b k : ℕ) (hb : 2 ≤ b) (hk : 1 ≤ k) (hx : 3 ≤ b^k)
    (d r m : ℕ) (hr : 2 ≤ r) (hlen : d*r=6*k) (hm : 0<m) (hsmall : m<b^d) :
    block b k ≠ repeatedWord b d r m := by
  intro heq
  have hv := block_value b k hk
  rw [heq] at hv
  rcases eq_or_lt_of_le hr with h2 | h2
  · subst r
    have hd : d = k*3 := by omega
    apply cannot_repeat_twice (b^k) hx
    rw [← hv]
    apply dvd_mul_of_dvd_right _ b
    unfold repeatedWord
    apply dvd_mul_of_dvd_right _ m
    simp [Finset.sum_range_succ, hd, pow_mul, Nat.add_comm]
  · rcases eq_or_lt_of_le (show 3 ≤ r by omega) with h3 | h3
    · subst r
      have hd : d = k*2 := by omega
      apply cannot_repeat_three_times (b^k) hx
      rw [← hv]
      apply dvd_mul_of_dvd_right _ b
      unfold repeatedWord
      apply dvd_mul_of_dvd_right _ m
      convert dvd_refl ((b^k)^4+(b^k)^2+1) using 1
      simp [Finset.sum_range_succ, hd, pow_mul]
      ring
    · have hd4 : d*4 ≤ 6*k := hlen ▸ Nat.mul_le_mul_left d (by omega : 4 ≤ r)
      have hd : d ≤ 2*k-1 := by omega
      have hdvd : b^(2*k-1) ∣ block b k := by
        refine ⟨((b^k)^2+2)^2, ?_⟩
        apply Nat.eq_of_mul_eq_mul_left (by omega : 0<b)
        rw [block_value b k hk, ← mul_assoc, ← pow_succ', show 2*k-1+1=2*k by omega,
          Nat.mul_comm 2 k, pow_mul]
        ring
      have hdiv := (pow_dvd_pow b hd).trans hdvd
      rw [heq] at hdiv
      have := Nat.mod_eq_zero_of_dvd hdiv
      rw [word_remainder b d r m (by omega) hsmall] at this
      omega

/-- The usual digit list has exactly 6k entries. -/
theorem block_digit_length (b k : ℕ) (hb : 2 ≤ b) (hk : 1 ≤ k) (hx : 3 ≤ b^k) :
    (Nat.digits b (block b k)).length = 6*k := by
  have h := block_leading_one b k hb hk hx
  have hlo := (Nat.lt_digits_length_iff hb (block b k)).2 h.1.le
  have hu : block b k < b^(6*k) := by
    calc
      block b k < 2*b^(6*k-1) := h.2
      _ ≤ b*b^(6*k-1) := Nat.mul_le_mul_right _ hb
      _ = b^(6*k) := by rw [← pow_succ', show 6*k-1+1=6*k by omega]
  have hhi := (Nat.digits_length_le_iff hb _).2 hu
  omega

private lemma word_list_value (b r : ℕ) (L : List ℕ) :
    Nat.ofDigits b (List.replicate r L).flatten =
      repeatedWord b L.length r (Nat.ofDigits b L) := by
  induction r with
  | zero => simp [repeatedWord]
  | succ r ih =>
    rw [List.replicate_succ, List.flatten_cons, Nat.ofDigits_append, ih]
    simp only [repeatedWord, Finset.sum_range_succ', pow_succ', pow_zero]
    rw [← Finset.mul_sum]
    ring

private lemma word_list_length (r : ℕ) (L : List ℕ) :
    (List.replicate r L).flatten.length = L.length * r := by
  induction r with
  | zero => simp
  | succ r ih => simp [List.replicate_succ, ih, Nat.mul_succ, Nat.add_comm]

/-- Primitivity expressed directly in terms of Mathlib's canonical base-b digit lists. -/
theorem block_digits_primitive (b k : ℕ) (hb : 2 ≤ b) (hk : 1 ≤ k) (hx : 3 ≤ b^k)
    (L : List ℕ) (r : ℕ) (hr : 2 ≤ r) :
    Nat.digits b (block b k) ≠ (List.replicate r L).flatten := by
  intro hl
  have hlen := block_digit_length b k hb hk hx
  rw [hl, word_list_length] at hlen
  have heq : block b k = repeatedWord b L.length r (Nat.ofDigits b L) := by
    rw [← word_list_value b r L, ← hl, Nat.ofDigits_digits]
  have hsmall : Nat.ofDigits b L < b^L.length := by
    apply Nat.ofDigits_lt_base_pow_length hb
    intro z hz
    apply Nat.digits_lt_base hb (m := block b k)
    rw [hl]
    exact List.mem_flatten_of_mem (List.mem_replicate.mpr ⟨by omega, rfl⟩) hz
  have hm : 0 < Nat.ofDigits b L := by
    by_contra! h
    have hz : Nat.ofDigits b L = 0 := by omega
    simp [repeatedWord, hz] at heq
    have hpositive := (block_leading_one b k hb hk hx).1
    omega
  exact block_primitive b k hb hk hx L.length r _ hr hlen hm hsmall heq

#print axioms block_digits_primitive
#print axioms block_digit_length

#print axioms block_leading_one
#print axioms block_primitive

#print axioms block_width
#print axioms base_candidates_composite
#print axioms all_repetitions_composite
end RepeatedBlockFamily
