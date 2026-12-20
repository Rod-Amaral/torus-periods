import TorusFiveBinaryIncidence
import TorusFiveDigitRules

/-! Checking the reverse incidence equations and identifying private parameters. -/
namespace Torus.BinaryCases.Geo
open Rigid
variable {p : ℕ} {a b d : ZMod p} {F : Frame p} {O : XY p}
  {A B : Finset (XY p)} {E : ZMod p → V p} {U : Root p}

def Reverse (E : ZMod p → V p) (R : Root p) :=
  ∀ t, R t = 0 ↔ ∃ u, Ray (E t) (mono u)

def BackHits (E : ZMod p → V p) (L : Chord p) :=
  ∀ x y t, L x y t = 0 → vol (E x) (E y) (mono t) = 0

def Separates (E : ZMod p → V p) := ∀ x y, Ray (E x) (E y) → x = y

theorem rev_hyper : BackHits (hyper a b d) (returnH a b d) := by
  intro x y t eq
  unfold vol mono hyper
  unfold returnH at eq
  linear_combination (x-y)*eq

theorem sep_para : Separates (para a b d) := by
  rintro x y ⟨s,_,eq⟩
  simp only [para,sm,mul_one,Prod.mk.injEq] at eq
  rw [eq.2.1,← eq.1,one_mul]

theorem sep_hyper : Separates (hyper a b d) := by
  rintro x y ⟨s,_,eq⟩
  simp only [hyper,sm,mul_one,Prod.mk.injEq] at eq
  rw [eq.1,← eq.2.1,one_mul]

variable [Fact p.Prime]

theorem rev_para_roots : Reverse (para a b d) (rp a b d) := by
  intro t
  constructor
  · intro h
    obtain ⟨u,e⟩ := (par_roots t).mp h
    have eq := e.flip
    obtain ⟨s,hs,r⟩ := e
    simp only [mono,para,sm,Prod.mk.injEq,mul_one] at r
    have tu : t = u := by rw [r.2.1,← r.1,one_mul]
    exact ⟨t,by rwa [← tu] at eq⟩
  rintro ⟨u,e⟩
  obtain ⟨s,_,r⟩ := e
  simp only [mono,para,sm,Prod.mk.injEq,mul_one] at r
  have tu : t = u := by rw [r.2.1,← r.1,one_mul]
  unfold rp quad
  rw [r.2.2,← r.1,one_mul,tu,sub_self]

theorem rev_hyp_roots : Reverse (hyper a b d) (reverseH a b d) := by
  intro t
  constructor
  · intro h
    unfold reverseH at h
    have ht : t ≠ 0 := by intro e; simp [e] at h
    refine ⟨t⁻¹,t,ht,?_⟩
    simp only [hyper,mono,sm,Prod.mk.injEq,mul_one,mul_inv_cancel₀ ht,true_and]
    field_simp
    linear_combination -h
  rintro ⟨u,s,hs,r⟩
  simp only [mono,hyper,sm,Prod.mk.injEq,mul_one] at r
  unfold reverseH
  rw [r.2.2,r.1]
  linear_combination (1+s*u)*r.2.1

theorem back_iff (a : Spans F) (X : Trace A O F mono) (Y : Trace B O F E)
    (test : Reverse E U) (t : ZMod p) : U t = 0 ↔ Y.pt t ∈ A := by
  rw [test]
  constructor
  · rintro ⟨u,h⟩
    have e := a.same (((Y.rep t).chain h).chain (X.rep u).flip)
    rw [e]
    exact X.mem u
  intro h
  obtain ⟨u,eu⟩ := X.cover _ h (Y.away t)
  have e := X.rep u
  rw [eu] at e
  exact ⟨u,(Y.rep t).flip.chain e⟩

#print axioms rev_hyp_roots
#print axioms back_iff
end Torus.BinaryCases.Geo
