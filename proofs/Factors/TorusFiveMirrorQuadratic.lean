import TorusFiveMirrorKernel
namespace Torus.Mirror
open Finset Torus.Tree Torus.RowGraph
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {f : ZMod p → ZMod p} {x y : ZMod p}

def Quad (g : F→F) := ∃ a b c : F, ∀ t:F, t≠0 → g t=a+b*t+c*t^2

theorem three_ne (big : 3<p) : (3:F)≠0 := by
  have nd : ¬p∣3 := fun d => Nat.not_le_of_lt big (Nat.le_of_dvd (by decide) d)
  simpa using mt (ZMod.natCast_eq_zero_iff 3 p).mp nd

theorem both_ne (big : 3<p) : (6:F)≠0 := by
  rw [show (6:F)=2*3 by norm_num]
  exact mul_ne_zero (RowGraph.two_ne (by omega)) (three_ne big)

theorem interpolate (a b c d : F) (g i j k : F→F)
    (hi : Quad i) (hj : Quad j) (hk : Quad k)
    (hd : d≠0) (e : ∀ t:F, t≠0 → d*g t=a*i t+b*j t+c*k t) :
    Quad g := by
  obtain ⟨x,y,z,eq⟩ := hi
  obtain ⟨u,v,w,er⟩ := hj
  obtain ⟨m,n,l,es⟩ := hk
  refine ⟨(a*x+b*u+c*m)/d,(a*y+b*v+c*n)/d,(a*z+b*w+c*l)/d,?_⟩
  intro t ht
  have h := e t ht
  rw [eq _ ht,er _ ht,es _ ht] at h
  apply mul_left_cancel₀ hd
  rw [h]
  field_simp
  ring

theorem Both.quads (h : Both f) (big : 3<p) :
    Quad (U f) ∧ Quad (V f) ∧ Quad (W f) := by
  have sample (x:F) (hx : x≠0) : Quad (kernel f x) := by
    refine ⟨U f x,V f x,W f x,?_⟩
    intro t ht
    rw [h.symmetry (by omega) hx ht,kernel]
    ring
  have build (a b c : F) (g : F→F) := interpolate a b c 6 g _ _ _
    (sample 1 one_ne_zero) (sample (-1) (by simp)) (sample 2 (RowGraph.two_ne (by omega)))
    (both_ne big)
  refine ⟨build 6 2 (-2) _ ?_,build 3 (-3) 0 _ ?_,build (-3) 1 2 _ ?_⟩ <;>
    intro t ht <;> unfold kernel <;> ring

#print axioms Both.quads
end Torus.Mirror
