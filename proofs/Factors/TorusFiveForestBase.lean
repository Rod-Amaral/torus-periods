import TorusFiveForestCost
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d s t k x y:ℕ} {f:ℕ→ZMod p} {A i l r:ZMod p}
variable {b m:ℕ}

def Reserve (p m b s:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (x:ℕ) :=
  ∃ d≤b, ∃ r:ZMod p, Shield p m (s+d) z x r

theorem Route.positive (g:Route p a z k) : 0<k := by
  induction g with
  | endAt _ => exact Nat.zero_lt_one
  | drop _ _ ih => exact ih
  | follow _ _ _ ih => exact ih
  | use => exact Nat.succ_pos _

theorem CanCut.base (odd:2<p) (cut:CanCut p a s z)
    (h:Feasible p (a+1) (2*(a+1)+1+s) z) :
    ∃ x<p^(a+1), Reserve p a (a+1) s z x ∧
      (a+1)*(p-1)*p^a≤massAbove p (a+1) s (a+1) z x := by
  induction s generalizing z with
  | zero =>
    obtain ⟨k,g⟩ := h.walk odd
    rw [show 2*(a+1)+1+0=a+1+(a+1+1) by omega] at h
    obtain ⟨x,hx,S,c,prop⟩ := g.empty odd h
    obtain ⟨⟨d,r⟩,hw⟩ := card_pos.mp (by rw [c];exact g.positive)
    refine ⟨x,hx,⟨d,(prop _ hw).1,r,?_⟩,?_⟩
    · rw [zero_add];exact (prop _ hw).2
    simpa only [massAbove,zero_add] using atom_total h.lip a (a+1) x
  | succ s ih =>
    obtain ⟨r,nr,g⟩ := cut 0 (Nat.succ_pos s)
    have q := spare h.lip (limited h.free) nr g
    have more : CanCut p a s (Torus.Tree.cut p (a+1) z) := by
      intro t ht
      obtain ⟨r,nr,v⟩ := cut (t+1) (by omega)
      exact ⟨r,nr,fun x hx => by rw [←shift_load h.lip q _ _ hx];exact v x hx⟩
    obtain ⟨x,hx,⟨d,hd,l,u⟩,v⟩ := ih more (h.cut q)
    refine ⟨x,hx,⟨d,hd,l,?_⟩,?_⟩
    · rw [show s+1+d=s+d+1 by omega];exact u.lift h.lip q hx
    apply v.trans_eq
    apply sum_congr rfl
    intro w _
    rw [show s+1+w.1=s+w.1+1 by omega,shift_load h.lip q _ _ hx]

theorem Reserve.limit (v:Reserve p m b s z x) (h:Feasible p (m+1) n z)
    (small:n≤m+1+(s+b+1)) (hx:x<p^(m+1)) :
    massAbove p b s (m+1) z x≤(b+1)*(p-1)*p^m := by
  obtain ⟨d,hd,r,u⟩ := v
  have hw : (d,r)∈Allowed p (b+1) :=
    allowed_iff.mpr ⟨Nat.lt_succ_of_le hd,.inl u.1⟩
  let L (w:ℕ×F) := load (m+1) (s+w.1) w.2 z x
  change (∑ w∈Allowed p (b+1),L w)≤_
  rw [←sum_erase_add _ _ hw,show L (d,r)=0 from u.2.1,add_zero]
  have g : ∀ w∈(Allowed p (b+1)).erase (d,r), L w≤p^m := by
    rintro ⟨j,l⟩ hj
    rcases (allowed_iff.mp (mem_erase.mp hj).2).2 with nl|e
    · exact load_any h.free hx nl
    exact top_limit h.free (by omega) hx l
  have G := sum_le_card_nsmul _ _ _ g
  rwa [smul_eq_mul,card_erase_of_mem hw,allowed_size (Nat.succ_pos b),Nat.add_sub_cancel] at G

#print axioms CanCut.base
#print axioms Reserve.limit
end Torus.Pencil
