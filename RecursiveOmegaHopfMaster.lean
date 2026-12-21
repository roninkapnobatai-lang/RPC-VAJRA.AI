/-
  Recursive Omega Hopf: fibers of the quaternionic Hopf map are the S³ orbits.

  Builds on `RecursiveOmegaHopfMap`.  Proves:
    * `Sphere3` is a group under quaternion multiplication,
    * the right action on `Sphere7` respects that group structure,
    * `hopfMap p = hopfMap q ↔ ∃ u : Sphere3, q = rightAct p u`.

  Key idea for the hard direction: if p = (a, b) and q = (c, d) have the same
  image, then u = ā c + b̄ d is a unit quaternion with a u = c and b u = d.
  No division and no case split on `a = 0` is needed.
-/

import RecursiveOmegaHopfMap

namespace RecursiveOmegaHopfMaster

open Quaternion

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
  obtain ⟨u, hau, hbu⟩ : ∃ u : ℍ, a * u = c ∧ b * u = d := by
    refine ⟨star a * c + star b * d, ?_, ?_⟩
    · rw [mul_add, mul_star_mul, ← mul_assoc, hab, mul_star_mul_self,
        ← add_smul]
      have h4 : normSq a + normSq d = 1 := by rw [← hnb]; exact hp'
      rw [h4, one_smul]
    · rw [mul_add, ← mul_assoc, hba, mul_star_mul_self, mul_star_mul,
        ← add_smul]
      have h4 : normSq c + normSq b = 1 := by rw [← hna]; exact hp'
      rw [h4, one_smul]
  have hau1 := congrArg (fun x => normSq x) hau
  have hbu1 := congrArg (fun x => normSq x) hbu
  simp only [normSq_multiplicative] at hau1 hbu1
  have hsum : (normSq a + normSq b) * normSq u = normSq c + normSq d := by
    rw [add_mul, hau1, hbu1]
  rw [hp', one_mul, hq'] at hsum
  refine ⟨⟨u, hsum⟩, ?_⟩
  apply Subtype.ext
  show (c, d) = (a * u, b * u)
  rw [hau, hbu]

/-- The fibers of the Hopf map S⁷ → S⁴ are exactly the S³ orbits. -/
theorem hopfMap_eq_iff (p q : Sphere7) :
    hopfMap p = hopfMap q ↔ ∃ u : Sphere3, q = rightAct p u := by
  constructor
  · exact exists_unit_of_hopfMap_eq p q
  · rintro ⟨u, rfl⟩
    exact (hopfMap_invariant p u).symm

end Fibers

#print axioms rightAct_one
#print axioms rightAct_mul
#print axioms exists_unit_of_hopfMap_eq
#print axioms hopfMap_eq_iff

end RecursiveOmegaHopfMaster
