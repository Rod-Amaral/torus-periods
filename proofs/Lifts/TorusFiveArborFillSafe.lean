import TorusFiveArborFillInterp
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


theorem scale_joint (R:0<r) (M:0<m) (k:ℕ) {u:ℤ→ℤ} (L:Local m u) :
    Joint (r*m) (larger r k f) ((pick m u f V).image Sum.inl):=by
  intro i I j J d D B
  obtain ⟨i,I₀,rfl⟩:=mem_image.mp I
  obtain ⟨j,J₀,rfl⟩:=mem_image.mp J
  obtain ⟨t,c,U,W⟩:=Rigid.shared_line M L I₀ J₀
  let g:=larger r k f
  have P:Pass (r*m) t (r*c) (g (Sum.inl i)) :=
    (scale_pass (P:=f i) R).mpr (mem_filter.mp U).2
  have Q:Pass (r*m) t (r*c) (g (Sum.inl j)) :=
    (scale_pass (P:=f j) R).mpr (mem_filter.mp W).2
  have E:=Int.natCast_dvd_natCast.mpr D
  unfold Pass at P Q
  exact (P.of_dvd E).trans (((B.mul_left _).add_right _).trans (Q.of_dvd E).symm)

theorem Safe.strip (R:0<r) (M:0<m) (A:Safe (r*m) k d) : Safe m k d:=by
  intro α f V H u U
  have K:=larger_size R m k V
  have G:=H.2
  have B:Bound (r*m) k (larger r k f) (addColumns r m k V):=by
    intro t c
    by_cases D:(r:ℤ)∣c
    · obtain ⟨z,rfl⟩:=D
      rw [inside R M]
      exact H.1 t z
    exact (outside R M _ t D).le

  have L:(pick m u f V).image (Sum.inl (β:=ℕ×Fin k))⊆addColumns r m k V:=by
    intro i I
    obtain ⟨i,H,rfl⟩:=mem_image.mp I
    exact inl_mem_disjSum.mpr (mem_filter.mp H).1
  have C:=A.clique (Nat.mul_pos R M) ⟨B,by omega⟩ L (scale_joint R M k U)
  rwa [card_image_of_injective _ Sum.inl_injective] at C

theorem Safe.restrict (M:0<m) (A:Safe m k d) (D:n∣m) : Safe n k d:=by
  obtain ⟨r,rfl⟩:=D
  rw [mul_comm n] at A
  exact A.strip (Nat.pos_of_ne_zero (by intro Z;rw [Z,mul_zero] at M;omega))
    (Nat.pos_of_ne_zero (by intro Z;rw [Z,zero_mul] at M;omega))

theorem Safe.occupied (hp:p.Prime) (R:Safe p k d) (A:Abundant p k d f V) :
    (Fill.occupied p f V).card≤k:=by
  let S:=Fill.occupied p f V
  have K (z:ZMod p) (L:z∈S):∃i∈V,(↑(f i).2:ZMod p)=z:=mem_image.mp L
  let u:=fun y:ℤ=> if L:(y:ZMod p)∈S then (f (K _ L).choose).1 else 0
  have T:Local p u:=by
    intro m D x y E
    rcases (Nat.dvd_prime hp).mp D with M|M
    · subst m;simp [Int.modEq_iff_dvd]
    subst m
    have B:=(ZMod.intCast_eq_intCast_iff x y p).mpr E
    have Q:u x=u y:=by unfold u;rw [B]
    rw [Q]
  have Q:S⊆Fill.occupied p f (pick p u f V):=by
    intro z Z
    let i:=(K z Z).choose
    have J:i∈V ∧ (↑(f i).2:ZMod p)=z:=(K z Z).choose_spec
    refine mem_image.mpr ⟨i,mem_filter.mpr ⟨J.1,?_⟩,J.2⟩
    unfold u
    rw [J.2,dite_eq_left Z]
  exact (card_le_card Q).trans (card_image_le.trans (R _ _ _ A _ T))


end Torus.Projection.Energy.Fill
