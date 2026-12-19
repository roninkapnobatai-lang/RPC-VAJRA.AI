/-
  Recursive Omega Hopf: compiler-checked foundations.

  This file is intentionally limited to statements whose proofs are checked
  by Lean 4 and Mathlib.
-/

import Mathlib.Algebra.Quaternion
import Mathlib.Tactic
import OuroborosKernel

-- Example: Connect your RPC domain directly to the Ouroboros operator (⟲)
-- and derive DualAspect symmetry via `unzip`

namespace RecursiveOmegaHopfMaster

open Quaternion

abbrev ℍ := Quaternion ℝ

section ProofRelevantPaths

/-- A small proof-relevant path type for higher identity examples. -/
inductive Path {A : Type u} : A → A → Type u where
  | refl (a : A) : Path a a

def symm {A : Type u} {x y : A} (p : Path x y) : Path y x :=
  match p with
  | Path.refl _ => Path.refl _

def concat {A : Type u} {x y z : A}
    (p : Path x y) (q : Path y z) : Path x z :=
  match p, q with
  | Path.refl _, Path.refl _ => Path.refl _

def vcomp {A : Type u} {x y : A} {p q r : Path x y}
    (α : Path p q) (β : Path q r) : Path p r :=
  concat α β

abbrev Loop2 (A : Type u) (base : A) : Type u :=
  Path (Path.refl base) (Path.refl base)

def id2 {A : Type u} (base : A) : Loop2 A base :=
  Path.refl (Path.refl base)

/-- In this minimal reflexive path model, both two-loop compositions agree. -/
theorem two_loop_compositions_equal
    {A : Type u} {base : A} (α β : Loop2 A base) :
    vcomp α β = vcomp β α := by
  cases α
  cases β
  rfl

theorem reflexive_two_loop
    {A : Type u} {base : A} (α : Loop2 A base) :
    α = id2 base := by
  cases α
  rfl

end ProofRelevantPaths

section QuaternionicAlgebra

def e0 : ℍ := ⟨1, 0, 0, 0⟩
def e1 : ℍ := ⟨0, 1, 0, 0⟩
def e2 : ℍ := ⟨0, 0, 1, 0⟩
def e3 : ℍ := ⟨0, 0, 0, 1⟩

lemma normSq_expand (q : ℍ) :
    normSq q = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
  rw [normSq_def']

lemma normSq_nonnegative (q : ℍ) : 0 ≤ normSq q :=
  Quaternion.normSq_nonneg (a := q)

lemma normSq_multiplicative (a b : ℍ) :
    normSq (a * b) = normSq a * normSq b :=
  normSq.map_mul a b

lemma self_mul_star_eq (q : ℍ) : q * star q = normSq q :=
  Quaternion.self_mul_star (a := q)

lemma star_mul_self_eq (q : ℍ) : star q * q = normSq q :=
  Quaternion.star_mul_self (a := q)

lemma one_add_normSq_ne_zero (q : ℍ) : 1 + normSq q ≠ 0 := by
  have h : 0 ≤ normSq q := Quaternion.normSq_nonneg (a := q)
  nlinarith

lemma e1_sq : e1 * e1 = -1 := by
  ext <;> simp [e1, Quaternion.mul_re, Quaternion.mul_imI,
    Quaternion.mul_imJ, Quaternion.mul_imK]

lemma e2_sq : e2 * e2 = -1 := by
  ext <;> simp [e2, Quaternion.mul_re, Quaternion.mul_imI,
    Quaternion.mul_imJ, Quaternion.mul_imK]

lemma e3_sq : e3 * e3 = -1 := by
  ext <;> simp [e3, Quaternion.mul_re, Quaternion.mul_imI,
    Quaternion.mul_imJ, Quaternion.mul_imK]

end QuaternionicAlgebra

section HopfSpheres

def Sphere7 := { p : ℍ × ℍ // normSq p.1 + normSq p.2 = 1 }
def Sphere4 := { b : ℍ × ℝ // normSq b.1 + b.2 ^ 2 = 1 }
def Sphere3 := { u : ℍ // normSq u = 1 }

def rightAct (p : Sphere7) (u : Sphere3) : Sphere7 :=
  ⟨(p.1.1 * u.1, p.1.2 * u.1), by
    have hp := p.2
    have hu := u.2
    simp only [normSq_multiplicative, hu, mul_one]
    exact hp⟩

theorem hopf_right_action_preserves_norm
    (p : Sphere7) (u : Sphere3) :
    normSq (rightAct p u).1.1 +
      normSq (rightAct p u).1.2 = 1 := by
  exact (rightAct p u).2

end HopfSpheres

section BasicGaugeAlgebra

/-- A simple real scalar coefficient used as a gauge-algebra sanity check. -/
noncomputable def bpstCoefficient (x : ℍ) : ℝ :=
  (1 + normSq x)⁻¹

theorem bpstCoefficient_is_defined (x : ℍ) :
    bpstCoefficient x * (1 + normSq x) = 1 := by
  dsimp [bpstCoefficient]
  exact inv_mul_cancel₀ (one_add_normSq_ne_zero x)

end BasicGaugeAlgebra

#check @two_loop_compositions_equal
#check @normSq_expand
#check @normSq_multiplicative
#check @hopf_right_action_preserves_norm
#check @bpstCoefficient_is_defined

end RecursiveOmegaHopfMaster
