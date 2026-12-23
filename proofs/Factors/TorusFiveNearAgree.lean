import TorusFiveNearFix
namespace Torus.Near
open Finset Tall Average TangentProof
open scoped Classical
variable {p q k d : ℕ} [Fact p.Prime] [Fact q.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable {S:Finset (XY p)} {V:Finset I}

theorem Grid.agree (h:Grid q p k d f) (wide:Wide q p d)
    {x:Q} (full:(scene p f x).card=p+1) (c:Q) :
    scene p f c⊆scene p f x := by
  by_contra no
  obtain ⟨V,w⟩ := h.find_core (h.rows x).1 full no
  obtain ⟨y,hy,ext⟩ := not_subset.mp no
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  have same := w.fix h (x:=x) rfl wide ext k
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

theorem Grid.oval (h:Grid q p k d f) (few:d<q) :
    ∃ x:Q,(scene p f x).card=p+1 := by
  by_contra! e
  have g : ∀ c:Q, (stripe f c).card ≤ p := by
    intro c
    have := (h.rows c).2.1
    have := (h.column c).1
    have := e c
    omega
  have s := sum_le_card_nsmul univ (fun c:Q => (part univ (base q f) c).card) p (fun c _ => g c)
  rw [total,card_univ,card_univ,ZMod.card,smul_eq_mul] at s
  have b := h.size
  rw [mul_add,mul_one] at b
  omega

#print axioms Grid.agree
#print axioms Grid.oval
end Torus.Near
