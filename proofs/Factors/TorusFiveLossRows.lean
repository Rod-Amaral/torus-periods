import TorusFiveLossBudget
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d b k x y:ℕ} {r i:ZMod p} {S:Finset (ℕ × ZMod p)}


def multRow (f:ZMod p→ZMod p) (x:ZMod p) := (univ.filter fun y => f y=f x).card

theorem multRow.pos (f:F→F) (x:F) : 0<multRow f x :=
  card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

theorem multRow.twin {f:F→F} {x:F} (h:1<multRow f x) :
    ∃ y, y≠x ∧ f y=f x := by
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp h
  by_cases e:u=x
  · exact ⟨v,fun g => ne (e.trans g.symm),(mem_filter.mp hv).2⟩
  exact ⟨u,e,(mem_filter.mp hu).2⟩

theorem multRow.diff (f:F→F) (act:Active f) (rep:∃ x y, y≠x ∧ f y=f x) :
    ∃ u v, multRow f u ≠ multRow f v := by
  by_contra! same
  obtain ⟨x,y,ne,eq⟩ := rep
  have two : 1<multRow f x := one_lt_card.mpr
    ⟨y,mem_filter.mpr ⟨mem_univ _,eq⟩,x,mem_filter.mpr ⟨mem_univ _,rfl⟩,ne⟩
  have size := card_eq_sum_card_fiberwise (s:=univ) (t:=univ.image f) (f:=f)
    (fun t ht => mem_image_of_mem f ht)
  rw [card_univ,ZMod.card,sum_congr (rfl : univ.image f=univ.image f)
      (g:=fun _ => multRow f x) (by
        intro t ht
        obtain ⟨u,_,rfl⟩ := mem_image.mp ht
        exact same u x),sum_const,smul_eq_mul] at size
  have d : multRow f x ∣ p := ⟨_,size.trans (mul_comm _ _)⟩
  rcases (Nat.dvd_prime (prime p)).mp d with bad|e
  · omega
  rw [e] at size
  have small : (univ.image f).card≤1 := by
    apply Nat.le_of_mul_le_mul_right _ (prime p).pos
    rw [one_mul]
    exact size.ge
  obtain ⟨u,v,uv⟩ := act
  exact uv (card_le_one.mp small _ (mem_image_of_mem f (mem_univ u)) _
    (mem_image_of_mem f (mem_univ v)))

theorem multRow.crossing (odd:2<p) (f:F→F→F) (act:∀ i, Active (f i))
    (rep:∃ x y, y≠x ∧ f 0 y=f 0 x) :
    ∃ i j l t:F, l≠i ∧ f l t≠f i j ∧ multRow (f l) t < multRow (f i) j := by
  by_contra! no
  have tied (i j l t:F) (li:l≠i) (ne:f l t≠f i j) :
      multRow (f i) j=multRow (f l) t :=
    le_antisymm (no i j l t li ne) (no l t i j li.symm ne.symm)
  have pick (i u:F) : ∃ t, f i t≠u := by
    obtain ⟨t,s,ne⟩ := act i
    by_cases e:f i t=u
    · exact ⟨s,fun v => ne (e.trans v.symm)⟩
    exact ⟨t,e⟩
  obtain ⟨x,y,ne⟩ := multRow.diff _ (act 0) rep
  let l:F := ((2:ℕ):F)
  have val : l.val=2 := ZMod.val_natCast_of_lt odd
  have l0 : l≠0 := by intro e;rw [e,ZMod.val_zero] at val;omega
  have l1 : l≠1 := by intro e;rw [e,ZMod.val_one] at val;omega
  obtain ⟨u,hu⟩ := pick 1 (f 0 x)
  obtain ⟨v,hv⟩ := pick l (f 0 y)
  apply ne
  rw [tied 0 x 1 u one_ne_zero hu]
  by_cases e:f l v=f 1 u
  · exact (tied 0 y 1 u one_ne_zero (e ▸ hv)).symm
  exact (tied 1 u l v l1 e).trans (tied 0 y l v l0 hv).symm

#print axioms multRow.crossing
end Torus.Pencil
