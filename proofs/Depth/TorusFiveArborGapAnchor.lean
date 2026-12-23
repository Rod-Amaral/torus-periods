import TorusFiveArborGapFix
namespace Torus.Near
open ArcGap Finset Tall Average TangentProof
open scoped Classical
variable {p q k d : ℕ} [Fact p.Prime] [Fact q.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable {S:Finset (XY p)} {V:Finset I}

theorem Grid.support (h:Grid q p k d f) (wide:Wide q p d)
    {x:Q} (A:Anchor S) (B:scene p f x⊆S) (c:Q) :
    scene p f c⊆S := by
  by_contra no
  obtain ⟨V,w⟩ := h.find_anchor A no
  obtain ⟨y,hy,ext⟩ := not_subset.mp no
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  have same := w.fix h (x:=x) B wide ext k
  have upper : V.card≤p+1 := by
    refine (h.section V ?_).1
    intro i hi l hl u hu
    exact ⟨(f l).1-(f i).1,(f u).1-(f i).1,1,0,by simp,
      by simpa using (same l hl i hi).sub_right (f i).2,
      by simp,by simpa using (same u hu i hi).sub_right (f i).2⟩
  have b := w.many
  unfold Wide at wide
  have z : loss d≤q*loss d := Nat.le_mul_of_pos_left _ (Tree.prime q).pos
  have t := Nat.le_mul_of_pos_left (2*(q*loss d)+4) (Tree.prime q).pos
  have eq : q*(p+1)=(q-1)*(p+1)+(p+1) := by
    rw [←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (Tree.prime q).pos]
  have u := Nat.le_mul_of_pos_left (p+1) (show 0<q-1 by have := (Tree.prime q).two_le;omega)
  omega


theorem Grid.anchor (h:Grid q p k d f) (large:7≤p) (few:d<2*q) (wide:Wide q p d):
    ∃A:Finset (XY p),Anchor A ∧ ∀c:Q,scene p f c⊆A:=by
  obtain ⟨x,H⟩:∃x:Q,p≤(scene p f x).card:=by
    by_contra! e
    have g : ∀ c:Q, (stripe f c).card ≤ p-1 := by
      intro c
      have := (h.rows c).2.1
      have := e c
      omega
    have s := sum_le_card_nsmul univ (fun c:Q => (part univ (base q f) c).card) (p-1) (fun c _ => g c)
    rw [total,card_univ,card_univ,ZMod.card,smul_eq_mul] at s
    have b := h.size
    rw [mul_add,mul_one] at b
    rw [Nat.mul_sub, mul_one] at s
    have E:q≤q*p:=Nat.le_mul_of_pos_right _ (by omega)
    omega
  have E:(scene p f x).card≤p+1:=by rw [(h.rows x).2.1];exact (h.column x).1
  obtain ⟨T,U,V⟩:=anchor_extend large (h.rows x).1 H E
  exact ⟨T,V,h.support wide V U⟩

#print axioms Grid.anchor
end Torus.Near
