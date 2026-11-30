import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.Group.Int.Units

/-! The one-period continuation is a permutation of the simple zeros.
This file verifies the parity obstruction for two repetitions of that period. -/

namespace QuantumZeroPaths

open Equiv

theorem doublePeriodSign {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) :
    Perm.sign (σ ^ 2) = 1 := by
  rw [pow_two, map_mul]
  apply Units.ext
  exact Int.isUnit_mul_self (Perm.sign σ).isUnit

theorem doublePeriod_ne_swap {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Perm α) {a b : α} (hab : a ≠ b) : σ ^ 2 ≠ Equiv.swap a b := by
  intro h
  have hs := congrArg Perm.sign h
  rw [doublePeriodSign, Perm.sign_swap hab] at hs
  exact (by decide : (1 : ℤˣ) ≠ -1) hs

#print axioms doublePeriodSign
#print axioms doublePeriod_ne_swap

end QuantumZeroPaths
