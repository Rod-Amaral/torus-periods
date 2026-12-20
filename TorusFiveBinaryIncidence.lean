import TorusFiveBinaryModel

/-! The incidence equations for the two normalized families. -/
namespace Torus.BinaryCases.Geo
variable {p : ℕ} {a b d : ZMod p}

theorem par_hits : Hits (para a b d) (front a b d) := by
  intro x y t eq
  unfold vol mono para
  unfold front quad at eq
  linear_combination (y-x)*eq

theorem hyp_hits : Hits (hyper a b d) (side a b d) := by
  intro x y t eq
  unfold vol mono hyper
  unfold side at eq
  linear_combination (y-x)*eq

theorem rev_hits (x y t : ZMod p) (e : back a b d x y t = 0) :
    vol (para a b d x) (para a b d y) (mono t) = 0 := by
  unfold vol mono para
  unfold back quad at e
  linear_combination (y-x)*e

variable [Fact p.Prime]

theorem par_roots : Recognize (para a b d) (rp a b d) := by
  intro t
  constructor
  · intro h
    unfold rp quad at h
    exact ⟨t,1,one_ne_zero,by simpa only [mono,para,sm,one_mul,Prod.mk.injEq,true_and] using sub_eq_zero.mp h⟩
  rintro ⟨u,s,_,eq⟩
  simp only [mono,para,sm,Prod.mk.injEq,mul_one] at eq
  rw [← eq.1,one_mul,one_mul] at eq
  unfold rp quad
  apply sub_eq_zero.mpr
  exact eq.2.2.trans (by rw [eq.2.1])

variable {P : Couple p}

theorem hyp_roots (nd : d ≠ 0) : Recognize (hyper a b d) (rh a b d) := by
  intro t
  constructor
  · intro h
    unfold rh at h
    have ht : t ≠ 0 := by
      intro hz
      simp [hz,nd] at h
    refine ⟨t⁻¹,t,ht,?_⟩
    simp only [mono,hyper,sm,Prod.mk.injEq,mul_one,mul_inv_cancel₀ ht,true_and]
    field_simp
    linear_combination h
  rintro ⟨u,s,hs,eq⟩
  simp only [mono,hyper,sm,Prod.mk.injEq,mul_one] at eq
  have inv : u = s⁻¹ := by
    apply mul_left_cancel₀ hs
    rw [← eq.1,mul_inv_cancel₀ hs]
  have h := eq.2.2
  rw [eq.2.1,inv] at h
  unfold rh
  rw [eq.2.1]
  field_simp at h
  linear_combination h

theorem Model.reverse (v : Model P (para a b d)) :
    Paint (rp a b d) (back a b d) := by
  obtain ⟨F,aF,⟨A⟩,⟨B⟩⟩ := v
  obtain ⟨tint,h⟩ := P.right
  have proj (x y) (e : B.pt x = A.pt y) : x = y := by
    have r := B.rep x
    rw [e] at r
    obtain ⟨s,_,eq⟩ := r.flip.chain (A.rep y)
    simp only [para,mono,sm,Prod.mk.injEq,mul_one] at eq
    rw [eq.2.1,← eq.1,one_mul]
  have privateB (x) (nx : rp a b d x ≠ 0) : B.pt x ∉ P.A := by
    intro mem
    obtain ⟨y,e⟩ := A.cover _ mem (B.away x)
    have xy := proj x y e.symm
    subst y
    apply nx
    apply (shared_iff (P:=P) aF A B par_roots x).mpr
    rw [e]
    exact B.mem x
  have inj : Function.Injective B.pt := by
    intro i j e
    have r := B.rep i
    rw [e] at r
    obtain ⟨s,_,eq⟩ := r.flip.chain (B.rep j)
    simp only [para,sm,Prod.mk.injEq,mul_one] at eq
    rw [eq.2.1,← eq.1,one_mul]
  refine ⟨tint ∘ B.pt,?_⟩
  intro x y t ne rx ry eq
  exact h _ (B.mem x) (privateB _ rx) _ (B.mem y) (privateB _ ry)
    (inj.ne ne) _ (A.mem t) (aF.line (B.rep x) (B.rep y) (A.rep t) (rev_hits x y t eq))

omit [Fact p.Prime] in
theorem no_model (vp : Verified (verifyP (p:=p))) (vh : Verified (verifyH (p:=p)))
    (P : Couple p) : False := by
  let _ : Fact p.Prime := ⟨P.hp⟩
  rcases normal P with ⟨a,b,d,ha,v⟩|⟨a,b,d,hd,v⟩
  · exact rejectP vp ha (v.one par_roots) (v.paint par_roots par_hits) v.reverse
  exact rejectH vh hd (v.one (hyp_roots hd)) (v.paint (hyp_roots hd) hyp_hits)

#print axioms no_model
end Torus.BinaryCases.Geo
