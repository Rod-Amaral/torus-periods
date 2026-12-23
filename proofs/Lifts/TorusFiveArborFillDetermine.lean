import TorusFiveArborFillExact
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


def stripe (r:ℕ) (z:ℤ) (i:ℕ) := scale r ((i:ℤ),z)

theorem one_column (M:0<m) (c:ℤ):
    ((range m).filter fun i:ℕ=>(i:ℤ)≡c [ZMOD m]).card=1 :=by
  let _:NeZero m:=⟨M.ne'⟩
  let x:ZMod m:=c
  apply card_eq_one.mpr
  refine ⟨x.val,?_⟩
  ext i
  rw [mem_filter,mem_range,mem_singleton,←ZMod.intCast_eq_intCast_iff,Int.cast_natCast]
  constructor
  · rintro ⟨L,Q⟩
    rw [←ZMod.val_natCast_of_lt L,Q]
  rintro rfl
  exact ⟨x.val_lt,ZMod.natCast_zmod_val _⟩

theorem stripe_supplied (R:0<r) (M:0<m) (z:ℤ) :
    Supplied (r*m) 1 (flat 1) (spare r m ×ˢ univ) (stripe r z) (range m):=by
  intro t c
  rw [flat_pick,card_product,spare_count R M,card_univ,Fintype.card_fin,mul_one]
  split
  · rename_i D
    obtain ⟨b,rfl⟩:=D
    have B:pick (r*m) (fun y=>t*y+r*b) (stripe r z) (range m)=
        (range m).filter fun i:ℕ=>(i:ℤ)≡t*z+b [ZMOD m]:=by
      ext i
      rw [pick,mem_filter,mem_filter]
      exact and_congr_right (fun _=>scale_pass (P:=(i,z)) R)
    rw [B,one_column M,zero_add]
  rename_i N
  have E:pick (r*m) (fun y=>t*y+c) (stripe r z) (range m)=∅:=by
    apply eq_empty_of_forall_notMem
    intro i I
    exact N (scale_dvd (P:=(i,z)) (t:=t) (m:=m) (mem_filter.mp I).2)
  rw [E,card_empty]

def Determined (m d:ℕ) :=
  ∀(α β γ:Type) (f:α→Point) (g:β→Point) (h:γ→Point)
    (V:Finset α) (U:Finset β) (S:Finset γ) (k:ℕ),U.card≤d → S.card≤d →
      Supplied m k f V g U → Supplied m k f V h S →
        ∀P:Point,mult m g U P=mult m h S P

theorem ambiguous (R:0<r) (M:1<m) (D:m≤d) : ¬Determined (r*m) d:=by
  intro K
  have A:=(K _ _ _ _ _ _ _ _ _ _ (by rwa [card_range]: (range m).card≤d)
    (by rwa [card_range]) (stripe_supplied R (by omega:0<m) 0)
    (stripe_supplied R (by omega:0<m) 1) (0,0))
  have L:0<mult (r*m) (stripe r 0) (range m) (0,0):=by
    exact card_pos.mpr ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),by simp [Same,stripe,scale]⟩⟩
  have Z:mult (r*m) (stripe r 1) (range m) (0,0)=0:=by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro i I
    have Y:=(mem_filter.mp I).2.2
    have E:r*m∣r:=by rw [←Int.natCast_dvd_natCast];simpa [stripe,scale,Int.modEq_iff_dvd] using Y
    have F:=Nat.le_of_dvd R E
    nlinarith
  omega

theorem determined (hm:0<m) : Determined m d ↔ Room m d:=by
  refine ⟨?_,fun R _ _ _ _ _ _ _ _ _ _ K L A B=>unique hm R K L A B⟩
  intro A p P J
  obtain ⟨r,H⟩:=J
  rw [H,mul_comm p] at A
  exact lt_of_not_ge (fun N=>ambiguous (Nat.pos_of_ne_zero (by intro Z;rw [Z,mul_zero] at H;omega))
    P.one_lt N A)

end Torus.Projection.Energy.Fill
