import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Quaternion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RecursiveOmegaHopfMaster

open Quaternion

abbrev ℍ := Quaternion ℝ

section QuaternionAlgebra

noncomputable def normSq (x : ℍ) : ℝ :=
  x.re * x.re + x.imI * x.imI + x.imJ * x.imJ + x.imK * x.imK

lemma normSq_expand (x : ℍ) :
    normSq x = x.re * x.re + x.imI * x.imI + x.imJ * x.imJ + x.imK * x.imK :=
  rfl

@[simp]
lemma normSq_zero : normSq (0 : ℍ) = 0 := by
  simp [normSq]

@[simp]
lemma normSq_one : normSq (1 : ℍ) = 1 := by
  simp [normSq]

lemma normSq_star_eq (x : ℍ) : normSq (star x) = normSq x := by
  rw [normSq_expand, normSq_expand]
  simp only [Quaternion.star_re, Quaternion.star_imI,
    Quaternion.star_imJ, Quaternion.star_imK]
  ring

lemma normSq_multiplicative (x y : ℍ) : normSq (x * y) = normSq x * normSq y := by
  rw [normSq_expand, normSq_expand, normSq_expand]
  simp only [Quaternion.mul_re, Quaternion.mul_imI,
    Quaternion.mul_imJ, Quaternion.mul_imK]
  ring

lemma normSq_double (x : ℍ) : normSq (x + x) = 4 * normSq x := by
  rw [normSq_expand, normSq_expand]
  simp only [Quaternion.add_re, Quaternion.add_imI,
    Quaternion.add_imJ, Quaternion.add_imK]
  ring

lemma self_mul_star_eq (x : ℍ) : x * star x = (normSq x : ℍ) := by
  rw [normSq_expand]
  ext <;> simp only [Quaternion.mul_re, Quaternion.mul_imI,
    Quaternion.mul_imJ, Quaternion.mul_imK, Quaternion.star_re,
    Quaternion.star_imI, Quaternion.star_imJ, Quaternion.star_imK,
    Quaternion.coe_re, Quaternion.coe_imI, Quaternion.coe_imJ,
    Quaternion.coe_imK] <;> ring

lemma star_mul_self_eq (x : ℍ) : star x * x = (normSq x : ℍ) := by
  rw [normSq_expand]
  ext <;> simp only [Quaternion.mul_re, Quaternion.mul_imI,
    Quaternion.mul_imJ, Quaternion.mul_imK, Quaternion.star_re,
    Quaternion.star_imI, Quaternion.star_imJ, Quaternion.star_imK,
    Quaternion.coe_re, Quaternion.coe_imI, Quaternion.coe_imJ,
    Quaternion.coe_imK] <;> ring

/-- Unit 3-sphere S³ ⊂ ℍ (isomorphic to SU(2)) -/
def Sphere3 := { u : ℍ // normSq u = 1 }

/-- Unit 4-sphere S⁴ ⊂ ℍ × ℝ -/
def Sphere4 := { s : ℍ × ℝ // normSq s.1 + s.2 ^ 2 = 1 }

/-- Unit 7-sphere S⁷ ⊂ ℍ × ℍ -/
def Sphere7 := { p : ℍ × ℍ // normSq p.1 + normSq p.2 = 1 }

/-- Right S³ action on S⁷: (a, b) · u = (a u, b u) -/
noncomputable def rightAct (p : Sphere7) (u : Sphere3) : Sphere7 :=
  ⟨(p.1.1 * u.1, p.1.2 * u.1), by
    have hp : normSq p.1.1 + normSq p.1.2 = 1 := p.2
    have hu : normSq u.1 = 1 := u.2
    show normSq (p.1.1 * u.1) + normSq (p.1.2 * u.1) = 1
    simp only [normSq_multiplicative, hu, mul_one]
    exact hp⟩

end QuaternionAlgebra

section Sphere3Group

noncomputable def Sphere3.mul (u v : Sphere3) : Sphere3 :=
  ⟨u.1 * v.1, by
    have hu : normSq u.1 = 1 := u.2
    have hv : normSq v.1 = 1 := v.2
    show normSq (u.1 * v.1) = 1
    rw [normSq_multiplicative, hu, hv, mul_one]⟩

noncomputable def Sphere3.one : Sphere3 :=
  ⟨1, by
    show normSq (1 : ℍ) = 1
    simp⟩

noncomputable def Sphere3.inv (u : Sphere3) : Sphere3 :=
  ⟨star u.1, by
    have hu : normSq u.1 = 1 := u.2
    show normSq (star u.1) = 1
    rw [normSq_star_eq, hu]⟩

noncomputable instance : Group Sphere3 where
  mul := Sphere3.mul
  one := Sphere3.one
  inv := Sphere3.inv
  mul_assoc u v w := Subtype.ext (mul_assoc u.1 v.1 w.1)
  one_mul u := Subtype.ext (one_mul u.1)
  mul_one u := Subtype.ext (mul_one u.1)
  inv_mul_cancel u := Subtype.ext (by
    have hu : normSq u.1 = 1 := u.2
    have h := star_mul_self_eq u.1
    rw [hu] at h
    show star u.1 * u.1 = 1
    simpa using h)

theorem rightAct_one (p : Sphere7) : rightAct p 1 = p := by
  apply Subtype.ext
  show (p.1.1 * (1 : ℍ), p.1.2 * (1 : ℍ)) = p.1
  simp

theorem rightAct_mul (p : Sphere7) (u v : Sphere3) :
    rightAct (rightAct p u) v = rightAct p (u * v) := by
  apply Subtype.ext
  show ((p.1.1 * u.1) * v.1, (p.1.2 * u.1) * v.1) =
    (p.1.1 * (u.1 * v.1), p.1.2 * (u.1 * v.1))
  simp only [mul_assoc]

end Sphere3Group

section HopfMapS7S4

/-- The quaternionic Hopf map S⁷ → S⁴, (a, b) ↦ (2 a b̄, |a|² − |b|²). -/
noncomputable def hopfMap (p : Sphere7) : Sphere4 :=
  ⟨(p.1.1 * star p.1.2 + p.1.1 * star p.1.2,
      normSq p.1.1 - normSq p.1.2), by
    have hp : normSq p.1.1 + normSq p.1.2 = 1 := p.2
    show normSq (p.1.1 * star p.1.2 + p.1.1 * star p.1.2) +
      (normSq p.1.1 - normSq p.1.2) ^ 2 = 1
    rw [normSq_double, normSq_multiplicative, normSq_star_eq]
    have key : 4 * (normSq p.1.1 * normSq p.1.2) +
        (normSq p.1.1 - normSq p.1.2) ^ 2 =
        (normSq p.1.1 + normSq p.1.2) ^ 2 := by ring
    rw [key, hp, one_pow]⟩

/-- For a unit quaternion `u`, `(a u)(b u)‾ = a b̄`. -/
lemma rightAct_cross (p : Sphere7) (u : Sphere3) :
    (p.1.1 * u.1) * star (p.1.2 * u.1) = p.1.1 * star p.1.2 := by
  have hu : normSq u.1 = 1 := u.2
  have hu1 : u.1 * star u.1 = 1 := by
    have h := self_mul_star_eq u.1
    rw [hu] at h
    simpa using h
  calc (p.1.1 * u.1) * star (p.1.2 * u.1)
      = (p.1.1 * u.1) * (star u.1 * star p.1.2) := by rw [star_mul]
    _ = p.1.1 * (u.1 * star u.1) * star p.1.2 := by simp only [mul_assoc]
    _ = p.1.1 * star p.1.2 := by rw [hu1, mul_one]

/-- The Hopf map is constant on orbits of the right S³ action. -/
theorem hopfMap_invariant (p : Sphere7) (u : Sphere3) :
    hopfMap (rightAct p u) = hopfMap p := by
  have hu : normSq u.1 = 1 := u.2
  apply Subtype.ext
  show ((p.1.1 * u.1) * star (p.1.2 * u.1) + (p.1.1 * u.1) * star (p.1.2 * u.1),
      normSq (p.1.1 * u.1) - normSq (p.1.2 * u.1)) =
    (p.1.1 * star p.1.2 + p.1.1 * star p.1.2, normSq p.1.1 - normSq p.1.2)
  rw [rightAct_cross]
  simp only [normSq_multiplicative, hu, mul_one]

/-- Sanity check: the point (1, 0) ∈ S⁷ maps to the north pole of S⁴. -/
noncomputable def northPole : Sphere7 := ⟨(1, 0), by simp⟩

theorem hopfMap_northPole : (hopfMap northPole).1.2 = 1 := by
  simp [hopfMap, northPole]

end HopfMapS7S4

section Fibers

lemma add_self_inj (x y : ℍ) (h : x + x = y + y) : x = y := by
  have hre := congrArg Quaternion.re h
  have hI := congrArg Quaternion.imI h
  have hJ := congrArg Quaternion.imJ h
  have hK := congrArg Quaternion.imK h
  simp only [Quaternion.add_re, Quaternion.add_imI,
    Quaternion.add_imJ, Quaternion.add_imK] at hre hI hJ hK
  ext <;> linarith

lemma mul_star_mul (a c : ℍ) : a * (star a * c) = normSq a • c := by
  rw [normSq_expand]
  ext <;> simp only [Quaternion.mul_re, Quaternion.mul_imI,
    Quaternion.mul_imJ, Quaternion.mul_imK, Quaternion.star_re,
    Quaternion.star_imI, Quaternion.star_imJ, Quaternion.star_imK,
    Quaternion.smul_re, Quaternion.smul_imI, Quaternion.smul_imJ,
    Quaternion.smul_imK, smul_eq_mul] <;> ring

lemma mul_star_mul_self (c d : ℍ) : (c * star d) * d = normSq d • c := by
  rw [normSq_expand]
  ext <;> simp only [Quaternion.mul_re, Quaternion.mul_imI,
    Quaternion.mul_imJ, Quaternion.mul_imK, Quaternion.star_re,
    Quaternion.star_imI, Quaternion.star_imJ, Quaternion.star_imK,
    Quaternion.smul_re, Quaternion.smul_imI, Quaternion.smul_imJ,
    Quaternion.smul_imK, smul_eq_mul] <;> ring

/-- Points of S⁷ with the same Hopf image differ by a unit quaternion. -/
theorem exists_unit_of_hopfMap_eq (p q : Sphere7)
    (h : hopfMap p = hopfMap q) : ∃ u : Sphere3, q = rightAct p u := by
  obtain ⟨⟨a, b⟩, hp⟩ := p
  obtain ⟨⟨c, d⟩, hq⟩ := q
  have hp' : normSq a + normSq b = 1 := hp
  have hq' : normSq c + normSq d = 1 := hq
  have h1 : a * star b + a * star b = c * star d + c * star d :=
    congrArg (fun s : Sphere4 => s.1.1) h
  have h2 : normSq a - normSq b = normSq c - normSq d :=
    congrArg (fun s : Sphere4 => s.1.2) h
  have hab : a * star b = c * star d := add_self_inj _ _ h1
  have hba : b * star a = d * star c := by
    have h3 := congrArg star hab
    rw [star_mul, star_mul, star_star, star_star] at h3
    exact h3
  have hna : normSq a = normSq c := by linarith
  have hnb : normSq b = normSq d := by linarith
  have hau : a * (star a * c + star b * d) = c := by
    have t1 : a * (star a * c) = normSq a • c := mul_star_mul a c
    have t2 : a * (star b * d) = normSq d • c := by
      calc a * (star b * d)
          = (a * star b) * d := by rw [← mul_assoc]
        _ = (c * star d) * d := by rw [hab]
        _ = normSq d • c := mul_star_mul_self c d
    calc a * (star a * c + star b * d)
        = a * (star a * c) + a * (star b * d) := mul_add a (star a * c) (star b * d)
      _ = normSq a • c + normSq d • c := by rw [t1, t2]
      _ = (normSq a + normSq d) • c := (add_smul (normSq a) (normSq d) c).symm
      _ = (normSq a + normSq b) • c := by rw [hnb]
      _ = (1 : ℝ) • c := by rw [hp']
      _ = c := one_smul ℝ c
  have hbu : b * (star a * c + star b * d) = d := by
    have t1 : b * (star a * c) = normSq c • d := by
      calc b * (star a * c)
          = (b * star a) * c := by rw [← mul_assoc]
        _ = (d * star c) * c := by rw [hba]
        _ = normSq c • d := mul_star_mul_self d c
    have t2 : b * (star b * d) = normSq b • d := mul_star_mul b d
    calc b * (star a * c + star b * d)
        = b * (star a * c) + b * (star b * d) := mul_add b (star a * c) (star b * d)
      _ = normSq c • d + normSq b • d := by rw [t1, t2]
      _ = (normSq c + normSq b) • d := (add_smul (normSq c) (normSq b) d).symm
      _ = (normSq a + normSq b) • d := by rw [hna]
      _ = (1 : ℝ) • d := by rw [hp']
      _ = d := one_smul ℝ d
  have hau1 := congrArg normSq hau
  have hbu1 := congrArg normSq hbu
  simp only [normSq_multiplicative] at hau1 hbu1
  have hsum : (normSq a + normSq b) * normSq (star a * c + star b * d) =
      normSq c + normSq d := by
    rw [add_mul, hau1, hbu1]
  rw [hp', one_mul, hq'] at hsum
  refine ⟨⟨star a * c + star b * d, hsum⟩, ?_⟩
  apply Subtype.ext
  show (c, d) = (a * (star a * c + star b * d), b * (star a * c + star b * d))
  rw [hau, hbu]

/-- The fibers of the Hopf map S⁷ → S⁴ are exactly the S³ orbits. -/
theorem hopfMap_eq_iff (p q : Sphere7) :
    hopfMap p = hopfMap q ↔ ∃ u : Sphere3, q = rightAct p u := by
  constructor
  { exact exists_unit_of_hopfMap_eq p q }
  { rintro ⟨u, rfl⟩
    exact (hopfMap_invariant p u).symm }

end Fibers


#print axioms hopfMap
#print axioms hopfMap_invariant
#print axioms hopfMap_northPole
#print axioms rightAct_one
#print axioms rightAct_mul
#print axioms exists_unit_of_hopfMap_eq
#print axioms hopfMap_eq_iff

end RecursiveOmegaHopfMaster
