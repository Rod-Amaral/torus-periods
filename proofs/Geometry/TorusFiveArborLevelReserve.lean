import TorusFiveArborLevelFrontBound
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

/-- Selected directions occupy a disjoint initial block. The remaining
    gaps still have to leave half a slot free in direction (D,s). -/
def Budget (p a b c:ℕ) [Fact p.Prime] (z:ℕ→ℤ):Prop:=
  ∀ x<p^(a+1),2*(∑w∈Allowed p (b+1) \ (range c ×ˢ units p),
    gap (a+1) w.1 w.2 z x)≤
    p^a+2*(∑w∈range c ×ˢ units p,load (a+1) w.1 w.2 z x)

theorem thinReserve (H:Feasible p (a+1) (a+1+(b+1)) z) (low:b+1≤a+1+c)
    (cd:c≤D) (db:D≤b) (N:s≠0) (L:Thin p a D s z):Budget p a b c z:=by
  intro x hx
  let T:=range c ×ˢ units p
  let S:=Allowed p (b+1) \ T
  have sub:T⊆Allowed p (b+1):=by
    rintro ⟨d,r⟩ hw
    obtain ⟨l,u⟩:=mem_product.mp hw
    exact allowed_iff.mpr ⟨lt_trans (mem_range.mp l) (by omega),.inl (mem_units.mp u)⟩
  have inS:(D,s)∈S:=by
    exact mem_sdiff.mpr ⟨allowed_iff.mpr ⟨Nat.lt_succ_of_le db,.inl N⟩,
      fun h=>cd.not_gt (mem_range.mp (mem_product.mp h).1)⟩
  let P (w:ℕ×F):=load (a+1) w.1 w.2 z x
  let G (w:ℕ×F):=gap (a+1) w.1 w.2 z x
  have U (w:ℕ×F) (hw:w∈S):P w+G w≤p^a:=by
    obtain ⟨lt,side⟩:=allowed_iff.mp (mem_sdiff.mp hw).1
    have B (y:ℕ) (hy:y<p^(a+1)):load (a+1) w.1 w.2 z y≤p^a:=by
      rcases side with v|v
      · exact load_any H.free hy v
      exact top_limit H.free (by omega) hy _
    have e:G w≤p^a-P w:=by
      apply gap_le
      intro y hy _
      have:=B y hy
      unfold P
      omega
    have u:P w≤p^a:=B x hx
    omega
  have W:2*(P (D,s)+G (D,s))≤p^a:=by
    have X:=L x hx
    have e:gap (a+1) D s z x≤p^a/2-load (a+1) D s z x:=by
      apply gap_le
      intro y hy _
      have:=L y hy
      omega
    dsimp [P,G]
    omega
  have bound:2*((∑ w∈S,P w)+(∑ w∈S,G w))+p^a≤2*(S.card*p^a):=by
    rw [←sum_add_distrib,←sum_erase_add _ _ inS]
    have V:=sum_le_card_nsmul (S.erase (D,s)) (fun w=>P w+G w) (p^a)
      (fun w hw=>U w (mem_erase.mp hw).2)
    rw [smul_eq_mul] at V
    have E:=congrArg (· *p^a) (card_erase_add_one inS)
    rw [add_mul,one_mul] at E
    omega
  have rem:S.card≤(a+1)*(p-1)+1:=by
    have e:=card_sdiff_add_card_eq_card sub
    rw [allowed_size (by omega),show T.card=c*(p-1) by simp [T,units_card]] at e
    have K:=Nat.mul_le_mul_right (p-1) low
    rw [Nat.add_mul (a+1) c] at K
    unfold S
    omega
  have g : (a+1)*(p-1)*p^a ≤ ∑ t∈Allowed p (b+1),P t:=atom_total H.lip _ _ _
  rw [←sum_sdiff sub] at g
  have V:=Nat.mul_le_mul_right (p^a) rem
  rw [add_mul,one_mul] at V
  change _≤(∑w∈S,P w)+∑w∈T,P w at g
  change 2*(∑w∈S,G w)≤p^a+2*(∑w∈T,P w)
  omega

#print axioms thinReserve

end Depth

end Torus.Pencil.Arbor
