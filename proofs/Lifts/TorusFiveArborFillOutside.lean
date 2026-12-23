import TorusFiveArborWHalf
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


def spare (r m:ℕ) := range (r*m) \ (range m).image (fun i=>r*i)

theorem mem_spare {i:ℕ} (_R:0<r) : i∈spare r m ↔ i<r*m ∧ ¬r∣i:=by
  constructor
  · intro H
    obtain ⟨I,W⟩:=mem_sdiff.mp H
    refine ⟨mem_range.mp I,?_⟩
    rintro ⟨j,rfl⟩
    exact W (mem_image.mpr ⟨j,mem_range.mpr (Nat.lt_of_mul_lt_mul_left (mem_range.mp I)),
      rfl⟩)
  rintro ⟨L,T⟩
  apply mem_sdiff.mpr
  refine ⟨mem_range.mpr L,?_⟩
  intro K
  obtain ⟨j,_,J⟩:=mem_image.mp K
  exact T ⟨j,J.symm⟩

theorem spare_card (R:0<r) (m:ℕ) : (spare r m).card+m=r*m:=by
  have K:(range m).image (fun i=>r*i)⊆range (r*m):=by
    intro i I
    obtain ⟨j,J,rfl⟩:=mem_image.mp I
    exact mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp J) R)
  have L:=card_sdiff_add_card_eq_card K
  rwa [card_image_of_injective _ (fun _ _ X=>Nat.eq_of_mul_eq_mul_left R X),
    card_range,card_range] at L

def flat (k:ℕ) (i:ℕ×Fin k):Point:=(i.1,0)

theorem flat_pick (s:Finset ℕ) (k n:ℕ) (t c:ℤ):
    pick n (fun y=>t*y+c) (flat k) (s ×ˢ univ)=
      (s.filter fun i:ℕ=>(i:ℤ)≡c [ZMOD n]) ×ˢ (univ:Finset (Fin k)) :=by
  ext i
  rw [pick,mem_filter,mem_product,mem_product,mem_filter]
  simp [flat]

theorem spare_count (R:0<r) (M:0<m) (c:ℤ):
    ((spare r m).filter fun i:ℕ=>(i:ℤ)≡c [ZMOD ↑(r*m:ℕ)]).card=
      if (r:ℤ)∣c then 0 else 1 :=by
  let _:NeZero (r*m):=⟨(Nat.mul_pos R M).ne'⟩
  let x:ZMod (r*m):=c
  have T (i:ℕ) (H:i<r*m) : (i:ℤ)≡c [ZMOD ↑(r*m:ℕ)] ↔ i=x.val:=by
    rw [←ZMod.intCast_eq_intCast_iff,Int.cast_natCast]
    exact ⟨fun Q=>by rw [←ZMod.val_natCast_of_lt H,Q],
      fun Q=>by rw [Q,ZMod.natCast_zmod_val]⟩
  have B (i:ℕ) (J:(i:ℤ)≡c [ZMOD ↑(r*m:ℕ)]):r∣i ↔ (r:ℤ)∣c:=by
    rw [←Int.natCast_dvd_natCast]
    exact (J.of_dvd (by rw [Nat.cast_mul];exact dvd_mul_right _ _)).dvd_iff
  split
  · rename_i C
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro i I
    obtain ⟨K,L⟩:=mem_filter.mp I
    exact (mem_spare R |>.mp K).2 ((B _ L).mpr C)
  rename_i C
  have U: (x.val:ℤ)≡c [ZMOD ↑(r*m:ℕ)]:=(T _ x.val_lt).mpr rfl
  apply card_eq_one.mpr
  refine ⟨x.val,?_⟩
  ext i
  rw [mem_filter,mem_spare R,mem_singleton]
  exact ⟨fun K=>(T _ K.1.1).mp K.2,fun K=>by
    subst i;exact ⟨⟨x.val_lt,mt (B _ U).mp C⟩,U⟩⟩

end Torus.Projection.Energy.Fill
