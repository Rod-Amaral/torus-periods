import TorusFiveBinaryHom

/-! The four reference points give the twenty candidates, and four
    restrictions on any two members of a single group. -/
namespace Torus.BinaryCases.Seven
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
variable {a b c d x y z : P}

def times (t : K) (x : H) : H := (t*x.1,t*x.2.1,t*x.2.2)

theorem volumes {A B C v w u : H} {r s t : K}
    (h : vol A B C ≠ 0) (ha : A = times r v) (hb : B = times s w) (hc : C = times t u) :
    vol v w u ≠ 0 := by
  intro e
  apply h
  rw [ha,hb,hc,show vol (times r v) (times s w) (times t u) = r*s*t*vol v w u by
    unfold vol times;ring,e,mul_zero]

theorem orig1 (a b c d : P) :
    change a b c d a = times ((det d b c)⁻¹ * det a b c) first := by
  simp [change,basis,scaled,hom,times,first,det]

theorem orig2 (a b c d : P) :
    change a b c d b = times ((det a d c)⁻¹ * det a b c) second := by
  simp [change,basis,scaled,hom,times,second,det]
  right;ring

theorem orig3 (a b c d : P) :
    change a b c d c = times ((det a b d)⁻¹ * det a b c) third := by
  simp [change,basis,scaled,hom,times,third,det]
  right;ring

theorem Frame.orig4 (f : Frame a b c d) :
    change a b c d d = times 1 one := by
  simp [change,basis,scaled,hom,times,one,f.dbc,f.adc,f.abd]

theorem Frame.normalize (f : Frame a b c d) (h : det x b c ≠ 0) :
    change a b c d x = times (change a b c d x).1 (aff (repr a b c d x)) := by
  have nz : (change a b c d x).1 ≠ 0 := mul_ne_zero (inv_ne_zero f.dbc) h
  simp [times,aff,repr,mul_div_cancel₀ _ nz]

theorem Frame.good (f : Frame a b c d)
    (u : det x b c ≠ 0) (v : det a x c ≠ 0) (w : det a b x ≠ 0)
    (e : det a d x ≠ 0) (g : det b d x ≠ 0) (j : det c d x ≠ 0) :
    allowed (repr a b c d x) := by
  have r := f.normalize u
  have h1 := volumes (f.keeps v) (orig1 ..) r (orig3 ..)
  have h2 := volumes (f.keeps w) (orig1 ..) (orig2 ..) r
  have h3 := volumes (f.keeps j) (orig3 ..) f.orig4 r
  have h4 := volumes (f.keeps g) (orig2 ..) f.orig4 r
  have h5 := volumes (f.keeps e) (orig1 ..) f.orig4 r
  simp [vol,first,second,third,aff,one,sub_eq_zero] at h1 h2 h3 h4 h5
  exact ⟨h1,h2,h3,Ne.symm h4,Ne.symm h5⟩

theorem Frame.edge_pair (f : Frame a b c d)
    (u : det x b c ≠ 0) (v : det y b c ≠ 0)
    (h : det a x y ≠ 0) (i : det b x y ≠ 0)
    (j : det c x y ≠ 0) (l : det d x y ≠ 0) :
    edge (repr a b c d x) (repr a b c d y) := by
  have r := f.normalize u
  have s := f.normalize v
  have h1 := volumes (f.keeps j) (orig3 ..) r s
  have h2 := volumes (f.keeps i) (orig2 ..) r s
  have h3 := volumes (f.keeps h) (orig1 ..) r s
  have h4 := volumes (f.keeps l) f.orig4 r s
  rw [show one = aff (1,1) by rfl,affine_vol] at h4
  simp [vol,first,second,third,aff,sub_eq_zero] at h1 h2 h3
  exact ⟨Ne.symm h1,h2,h3,h4⟩

theorem Frame.arc (f : Frame a b c d)
    (u : det x b c ≠ 0) (v : det y b c ≠ 0) (w : det z b c ≠ 0)
    (h : det x y z ≠ 0) :
    det (repr a b c d x) (repr a b c d y) (repr a b c d z) ≠ 0 := by
  rw [← affine_vol]
  exact volumes (f.keeps h) (f.normalize u) (f.normalize v) (f.normalize w)

#print axioms Frame.good
#print axioms Frame.edge_pair
#print axioms Frame.arc
end Torus.BinaryCases.Seven
