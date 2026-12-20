import TorusFiveBinaryCouple

/-! Transporting incidence and equality from projective coordinates. -/
namespace Torus.BinaryCases.Geo
variable {p : ℕ}
abbrev V (p : ℕ) := ZMod p × ZMod p × ZMod p
abbrev Frame (p : ℕ) := XY p → V p

def sm (s : ZMod p) (x : V p) : V p := (s*x.1,s*x.2.1,s*x.2.2)
def dot (a x : V p) := a.1*x.1+a.2.1*x.2.1+a.2.2*x.2.2
def vol (x y z : V p) :=
  x.1*(y.2.1*z.2.2-y.2.2*z.2.1) +
  x.2.1*(y.2.2*z.1-y.1*z.2.2) + x.2.2*(y.1*z.2.1-y.2.1*z.1)

def Spans (F : Frame p) : Prop :=
  ∀ f, Form f → ∃ a : V p, ∀ x, f x = dot a (F x)

def Ray (u v : V p) : Prop := ∃ s : ZMod p, s ≠ 0 ∧ u = sm s v

def mono (t : ZMod p) : V p := (1,t,t^2)

theorem scales (a b c x y z : V p) :
    vol (dot a x,dot b x,dot c x) (dot a y,dot b y,dot c y)
      (dot a z,dot b z,dot c z) = vol a b c * vol x y z := by
  unfold vol dot
  ring

theorem dot_scale (a x : V p) (r : ZMod p) : dot a (sm r x) = r*dot a x := by
  unfold dot sm
  ring

theorem scale_vol (a b c : ZMod p) (x y z : V p) :
    vol (sm a x) (sm b y) (sm c z) = a*b*c*vol x y z := by
  unfold vol sm
  ring

variable {F : Frame p} {x y z : XY p} {a b c : V p}

theorem Spans.coords (h : Spans F) :
    ∃ a b c : V p, ∀ x, (1,x.1,x.2) = (dot a (F x),dot b (F x),dot c (F x)) := by
  obtain ⟨i,hi⟩ := h (fun _ => 1) ⟨0,0,1,fun _ => by simp⟩
  obtain ⟨j,hj⟩ := h (fun t => t.1) ⟨1,0,0,fun _ => by simp⟩
  obtain ⟨k,hk⟩ := h (fun t => t.2) ⟨0,1,0,fun _ => by simp⟩
  exact ⟨i,j,k,fun t => Prod.ext (hi t) (Prod.ext (hj t) (hk t))⟩

theorem Spans.line (h : Spans F) (ha : Ray (F x) a) (hb : Ray (F y) b)
    (hc : Ray (F z) c) (col : vol a b c = 0) : det x y z = 0 := by
  obtain ⟨i,j,k,e⟩ := h.coords
  obtain ⟨u,_,hu⟩ := ha
  obtain ⟨v,_,hv⟩ := hb
  obtain ⟨w,_,hw⟩ := hc
  rw [show det x y z = vol (1,x.1,x.2) (1,y.1,y.2) (1,z.1,z.2) by unfold det vol;ring,
    e x,e y,e z,scales,hu,hv,hw,scale_vol,col,mul_zero,mul_zero]

theorem Spans.same (h : Spans F) (hr : Ray (F x) (F y)) : x = y := by
  obtain ⟨i,j,k,e⟩ := h.coords
  obtain ⟨r,_,eq⟩ := hr
  have t := e x
  rw [eq,dot_scale,dot_scale,dot_scale] at t
  have u := e y
  simp only [Prod.mk.injEq] at t u
  have re : r = 1 := by rw [← u.1,mul_one] at t; exact t.1.symm
  exact Prod.ext (by rw [t.2.1,← u.2.1,re,one_mul]) (by rw [t.2.2,← u.2.2,re,one_mul])

variable [Fact p.Prime]

theorem Ray.chain (ab : Ray a b) (bc : Ray b c) : Ray a c := by
  obtain ⟨r,hr,rfl⟩ := ab
  obtain ⟨s,hs,rfl⟩ := bc
  exact ⟨r*s,mul_ne_zero hr hs,by simp [sm,mul_assoc]⟩

theorem Ray.flip (ab : Ray a b) : Ray b a := by
  obtain ⟨r,hr,rfl⟩ := ab
  exact ⟨r⁻¹,inv_ne_zero hr,by simp [sm,hr]⟩

theorem mono_ne {t u : ZMod p} (h : Ray (mono t) (mono u)) : t = u := by
  obtain ⟨r,_,eq⟩ := h
  simp only [mono,sm,mul_one,Prod.mk.injEq] at eq
  rw [eq.2.1,← eq.1,one_mul]

#print axioms Spans.line
#print axioms Spans.same
end Torus.BinaryCases.Geo
