import TorusFivePairedFork

namespace Torus.Paired
open Finset Tall Shear
open scoped Classical
variable {a p k l : ℕ} [Fact p.Prime] {B : Board a p} {z : ZMod p}
    {F G : ZMod p → Idx a p} {b c : ℤ}

variable {u : ℤ} {S T : Finset (ZMod p)} {x y : ℤ}

theorem Fork.rigid (d : Fork B z b l u S T) (odd : 2<p)
    (hx : Agree l b x) (hy : Agree l b y) (f : Column B z x F) (g : Column B z y G) :
    ∀ r, B.high (F r)=B.high (G r) := by
  have sub (n j : ℕ) (h : a+1≤j+n) (lo : l≤j) (hi : j≤a+1)
      {x y : ℤ} {F G : ZMod p → Idx a p}
      (bx : Agree l b x) (xy : Agree j x y) (f : Column B z x F) (g : Column B z y G) :
      ∀ r, B.high (F r)=B.high (G r) := by
    induction n generalizing j x y F G with
    | zero =>
      have e := f.unique g odd (down xy (by omega))
      rw [e]
      exact fun _ => rfl
    | succ n ih =>
      by_cases last : j=a+1
      · have e := f.unique g odd (down xy (by omega))
        rw [e]
        exact fun _ => rfl
      have recu := @ih (j+1) (by omega) (by omega) (by omega)
      by_cases ne : Agree (j+1) x y
      · exact recu bx ne f g
      obtain ⟨E,e,es,et⟩ := d.step bx f odd lo (by omega)
      have left := f.toTrack.interp e odd d.left (by
        intro r hr
        obtain ⟨U,ur,hU⟩ := e.as_column odd r
        rw [← hU]
        exact recu bx (es r hr) f ur r)
      have right := g.toTrack.interp e odd d.right (by
        intro r hr
        obtain ⟨U,ur,hU⟩ := e.as_column odd r
        rw [← hU]
        have eq := (same_side (et r hr).1 xy ne).resolve_left (et r hr).2
        exact recu (bx.trans (down xy lo)) eq g ur r)
      exact fun r => (left r).trans (right r).symm
  have := d.low
  exact sub (a+1) l (by omega) le_rfl (by omega) hx (hx.symm.trans hy) f g

#print axioms Fork.rigid
end Torus.Paired
