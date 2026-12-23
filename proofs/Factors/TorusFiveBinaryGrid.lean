import TorusFiveBinaryThree

namespace Torus.BinaryThree
open Finset Tall
variable {n : ℕ} (B : Board n)

abbrev low : H n →+* Par := ZMod.castHom (show 2 ∣ M n from dvd_pow_self _ (Nat.succ_ne_zero n)) Par
def Board.X (i : I n) : H n := (B.f i).1
def Board.Y (i : I n) : H n := ↑((B.f i).2/2)
def Board.high (i : I n) : K := ↑((B.f i).2/3)

theorem Board.lowX (i) : low (B.X i)=B.x i := by rw [Board.X,Board.x,map_intCast]
theorem Board.lowY (i) : low (B.Y i)=B.y i := by rw [Board.Y,Board.y,map_intCast]

theorem Board.grid (r : K) :
    ∃ g : H n × Par → I n, Function.Injective g ∧ (∀ j, B.r (g j)=r) ∧
      (∀ j, B.X (g j)=j.1) ∧ (∀ j, B.par (g j)=j.2) ∧
      (∀ i, B.r i=r → g (B.X i,B.par i)=i) ∧
      (∀ x y : H n, ∀ s : Par, low x=low y → B.y (g (x,s))=B.y (g (y,s))) := by
  obtain ⟨f,inj,rr,c⟩ := B.slice r
  let p (i : Shear.Ix 2 (n+1)) := (B.X (f i),B.par (f i))
  have onto : Function.Surjective p := by
    rintro ⟨x,s⟩
    obtain ⟨v,rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨i,hi,dx⟩ := Shear.prescribed c s v
    exact ⟨i,Prod.ext (((ZMod.intCast_eq_intCast_iff _ _ (M n)).mpr
      (Int.modEq_iff_dvd.mpr (by rw [M,Nat.cast_pow];exact dx))).symm) hi⟩
  have inv := ((Fintype.bijective_iff_surjective_and_card p).mpr
    ⟨onto,by simp [H,Par,Shear.Ix,M,ZMod.card,mul_comm]⟩).1
  choose v hv using onto
  let g (j) := f (v j)
  have ex (j) : B.X (g j)=j.1 := congrArg Prod.fst (hv j)
  have ep (j) : B.par (g j)=j.2 := congrArg Prod.snd (hv j)
  have gv : Function.Injective v := Function.LeftInverse.injective hv
  have self (j) : g (B.X (f j),B.par (f j))=f j := congrArg f (inv (hv (p j)))
  refine ⟨g,inj.comp gv,fun _ => rr _,ex,ep,?_,?_⟩
  · intro i ri
    let S := part univ B.r r
    have e : (univ.image f)=S := by
      apply eq_of_subset_of_card_le
      · intro w hw
        obtain ⟨b,_,rfl⟩ := mem_image.mp hw
        exact mem_part.mpr ⟨mem_univ _,rr b⟩
      rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
      let b := (equivFin S).symm
      apply row_bound (by unfold M;positivity : 0 < M n) (n:=N n)
      refine ⟨fun j => B.f (b j),?_⟩
      have m (j) := (mem_part.mp (b j).property).2
      have bi : Function.Injective (fun j => (b j).val) := fun _ _ he => b.injective (Subtype.ext he)
      intro u v w uv uw vw h
      exact B.avoid (bi.ne uv) (bi.ne uw) (bi.ne vw) h
        (B.vertical3 ((m v).trans (m u).symm) ((m w).trans (m u).symm))
    obtain ⟨k,_,rfl⟩ := mem_image.mp (show i ∈ univ.image f by rw [e];exact mem_part.mpr ⟨mem_univ _,ri⟩)
    exact self k
  intro x y s h
  by_cases hn : n=0
  · subst n
    have xy : x=y := (by decide : ∀ x y : H 0, low x=low y → x=y) _ _ h
    rw [xy]
  have hx : (2:ℤ) ∣ (B.f (g (x,s))).1 - (B.f (g (y,s))).1 := by
    apply Int.modEq_iff_dvd.mp
    apply (ZMod.intCast_eq_intCast_iff _ _ 2).mp
    change B.x _=B.x _
    rw [← B.lowX,← B.lowX,ex,ex]
    exact h.symm
  obtain ⟨i,dx,dy⟩ := Shear.match_row (a:=n+1) Nat.prime_two c (v (x,s)) (B.f (g (y,s))).1
    (j:=1) (by omega) hx
  have eq : B.X (f i)=B.X (g (y,s)) := ((ZMod.intCast_eq_intCast_iff _ _ (M n)).mpr
    (Int.modEq_iff_dvd.mpr (by rw [M,Nat.cast_pow];exact dx))).symm
  have ey : B.par (f i)=B.par (g (x,s)) := ((ZMod.intCast_eq_intCast_iff _ _ 2).mpr
    (Int.modEq_iff_dvd.mpr ((dvd_pow_self _ (by decide : 1+1 ≠ 0)).trans dy))).symm
  have d : g (y,s)=f i := by
    have q := self i
    rwa [eq,ey,ex,ep] at q
  rw [← d] at dy
  rw [Board.y,Board.y,ZMod.intCast_eq_intCast_iff]
  change ((B.f (g (x,s))).2/2)%2 = ((B.f (g (y,s))).2/2)%2
  change (4:ℤ) ∣ (B.f (g (y,s))).2-(B.f (g (x,s))).2 at dy
  omega

#print axioms Board.grid
end Torus.BinaryThree
