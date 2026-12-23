import TorusFiveBinarySpread
namespace Torus.BinaryThree
open Finset Tall
variable {n : ℕ} (B : Board n)

def Board.active (r : K) (s d : Par) :=
  ∀ i, B.r i=r → B.par i=s → B.tag i=d

def Board.ray (t : H n) (i : I n) := B.X i-t*B.Y i

theorem Board.on_ray {i j k : I n} (t : H n) {s : Par}
    (pi : B.par i=s) (pj : B.par j=s) (pk : B.par k=s)
    (hj : B.ray t j=B.ray t i) (hk : B.ray t k=B.ray t i) :
    Line (M n) (N n) (B.f i) (B.f j) (B.f k) := by
  let S := univ.filter (fun v => B.par v = s)
  have mem {v} (h : B.par v=s) : v ∈ S := mem_filter.mpr ⟨mem_univ _,h⟩
  have sm : ∀ a ∈ S, ∀ b ∈ S, (B.f a).2 ≡ (B.f b).2 [ZMOD (2:ℕ)] :=
    fun _ e _ f => (ZMod.intCast_eq_intCast_iff _ _ 2).mp
      ((mem_filter.mp e).2.trans (mem_filter.mp f).2.symm)
  exact Tall.tilt (n:=M n) B.f S 2 sm t (B.ray t i)
    i (Tall.mem_part.mpr ⟨mem pi,rfl⟩) j (Tall.mem_part.mpr ⟨mem pj,hj⟩)
    k (Tall.mem_part.mpr ⟨mem pk,hk⟩)

theorem Board.bit {t : H n} (e : low t=1) (i) : low (B.ray t i)=B.tag i := by
  rw [Board.ray,map_sub,map_mul,e,one_mul,B.lowX,B.lowY,Board.tag]
  exact (by decide : ∀ a b : Par, a-b=b-a) _ _

theorem Board.join {i j : I n} (ne : B.x i≠B.x j) (same : B.tag i=B.tag j) :
    ∃ t : H n, low t=1 ∧ B.ray t j=B.ray t i := by
  have dy : B.y i ≠ B.y j := by
    intro ey
    rw [Board.tag,Board.tag,ey,sub_right_inj] at same
    exact ne same
  have odd : ¬ (B.f i).2/2 ≡ (B.f j).2/2 [ZMOD (2:ℕ)] :=
    fun he => dy ((ZMod.intCast_eq_intCast_iff ..).mpr he)
  obtain ⟨t,ht⟩ := shift (a:=n+1) Nat.prime_two (by omega) odd (B.X i) (B.X j)
  change B.ray t i=B.ray t j at ht
  refine ⟨t,?_,ht.symm⟩
  have he := congrArg low ht
  simp only [Board.ray,map_sub,map_mul,B.lowX,B.lowY] at he
  exact (by decide : ∀ a b c d t : Par, a≠b → a-t*c=b-t*d → t=1) _ _ _ _ _ ne he

theorem side (d : Par) : 2 * (univ.filter fun x : H n => low x=d).card=M n := by
  let S (d : Par) := univ.filter fun x : H n => low x=d
  have eq (a b : Par) : (S a).card=(S b).card := by
    obtain ⟨t,ht⟩ := ZMod.intCast_surjective (b-a)
    have mv : low (t:H n)=b-a := by rw [map_intCast,ht]
    apply card_bij' (fun (x : H n) _ => x+(t:H n)) (fun (y : H n) _ => y-(t:H n))
    · intro x hx
      simp only [S,mem_filter,mem_univ,true_and] at hx ⊢
      rw [map_add,hx,mv];ring
    · intro y hy
      simp only [S,mem_filter,mem_univ,true_and] at hy ⊢
      rw [map_sub,hy,mv];ring
    · intro x _;simp
    intro y _;simp
  have h : (univ : Finset (H n)).card = ∑ b : Par, (S b).card :=
    card_eq_sum_card_fiberwise (f:=low) (fun _ _ => mem_univ _)
  rw [card_univ,ZMod.card] at h
  have e := sum_congr (rfl : (univ : Finset Par)=univ) (fun b _ => eq b d)
  rw [e,sum_const,card_univ,ZMod.card,smul_eq_mul] at h
  exact h.symm

theorem Board.meets {r : K} {s d : Par} (ac : B.active r s d) {t b : H n}
    (ht : low t=1) (hb : low b=d) :
    ∃ i j, i ≠ j ∧ B.r i=r ∧ B.r j=r ∧ B.par i=s ∧ B.par j=s ∧ B.ray t i=b ∧ B.ray t j=b := by
  obtain ⟨f,inj,rr,_,ep,_,_⟩ := B.grid r
  let g (x : H n) := f (x,s)
  have gi : Function.Injective g := fun _ _ e => congrArg Prod.fst (inj e)
  have rg (x) : B.r (g x)=r := rr _
  have sg (x) : B.par (g x)=s := ep _
  let S := univ.filter (fun x : H n => low x=d)
  let F (x) := B.ray t (g x)
  let A (b) := univ.filter (fun x => F x=b)
  have total : (univ : Finset (H n)).card = ∑ x ∈ S, (A x).card :=
    card_eq_sum_card_fiberwise (f:=F) (fun x _ => mem_filter.mpr
      ⟨mem_univ _,(B.bit ht _).trans (ac _ (rg _) (sg _))⟩)
  have le (v : H n) (_ : v ∈ S) : (A v).card ≤ 2 := by
    let e := (equivFin (A v)).symm
    have mem (j) : B.ray t (g (e j))=v := (mem_filter.mp (e j).property).2
    have ge : Function.Injective (fun j => g (e j)) :=
      fun _ _ h => e.injective (Subtype.ext (gi h))
    by_contra! h
    let i := (⟨0,by omega⟩ : Fin (A v).card)
    let j := (⟨1,by omega⟩ : Fin (A v).card)
    let k := (⟨2,by omega⟩ : Fin (A v).card)
    exact B.avoid (ge.ne (show i ≠ j by simp [i,j])) (ge.ne (show i ≠ k by simp [i,k]))
      (ge.ne (show j ≠ k by simp [j,k]))
      (B.on_ray t (sg _) (sg _) (sg _) ((mem j).trans (mem i).symm) ((mem k).trans (mem i).symm))
      (B.vertical3 ((rg _).trans (rg _).symm) ((rg _).trans (rg _).symm))
  have sz : ∑ x ∈ S, (A x).card = ∑ _x ∈ S, (2:ℕ) := by
    rw [← total,card_univ,ZMod.card,sum_const,smul_eq_mul,mul_comm]
    exact (side d).symm
  have full := (sum_eq_sum_iff_of_le le).mp sz b (mem_filter.mpr ⟨mem_univ _,hb⟩)
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (show 1 < (A b).card by omega)
  exact ⟨g i,g j,gi.ne ne,rg _,rg _,sg _,sg _,(mem_filter.mp hi).2,(mem_filter.mp hj).2⟩

#print axioms Board.meets
end Torus.BinaryThree
