import TorusFiveSpinTwo
namespace Torus.Mirror.Spin
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}
open Torus.Chord Torus.Strips Torus.Stack
variable {a b c d q n:ℕ} {I:Type} [Fintype I] {G:I→Point}
variable {i j:I} {A B:ZMod p→I}

theorem vertical (hc:c.Prime) (odd:2<c) (h:Uniform c (c^(k+1)) G) (ne:i≠j)
    (x:col c (G i)=col c (G j)) (e:(G j).2≡(G i).2 [ZMOD (c^k:ℕ)]) : False := by
  let _:Fact c.Prime:=⟨hc⟩
  have all (r:I) : (G r).2≡(G i).2 [ZMOD (c^k:ℕ)] := by
    by_cases v:i=r
    · rw [v]
    by_cases u:j=r
    · exact u ▸ e
    exact (slope_step hc x (h.2 i j r ne v u) e).2
  have H:Uniform c c (fun t=>TwoRows.cut (c^k) (G t)):=by
    refine ⟨h.1,?_⟩
    intro a b d ab ad bd L
    apply h.2 a b d ab ad bd
    apply (TwoRows.cut_line (Nat.lt_succ_self k)
      ((all b).trans (all a).symm) ((all d).trans (all a).symm)).mpr
    simpa using L
  have t:2*c≤tau c c:=(tau_isGreatest hc.one_lt hc.pos).2
    ((hasSet_iff hc.one_lt hc.pos).mpr H.mass)
  rw [plane c hc odd] at t
  omega

variable {Q:ZMod c→ZMod p→I}

theorem ArrayOn.minimum (hc:c.Prime) (odd:2<c) (s:ArrayOn c p G Q)
    (h:Uniform (c*p) (c^(k+1)*p^2) G) (cp:(c*c^(k+1)).Coprime (p*p^2)) : p≤c^k := by
  let _:NeZero c:=⟨hc.ne_zero⟩
  by_contra! less
  obtain ⟨x,y,ne,e⟩:=Fintype.exists_ne_map_eq_of_card_lt
    (fun x:ZMod p=>low (c^k) (G (Q 0 x))) (by simpa only [ZMod.card] using less)
  have H:=s.uniform h cp ne
  exact vertical hc odd H (i:=(false,0)) (j:=(true,0)) (by simp)
    ((s.left 0 x).trans (s.left 0 y).symm) ((ZMod.intCast_eq_intCast_iff _ _ _).mp e.symm)

#print axioms vertical
#print axioms ArrayOn.minimum

end
end Torus.Mirror.Spin
