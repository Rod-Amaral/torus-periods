import TorusFiveArborFillOutside
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


def scale (r:ℕ) (P:Point):Point := (r*P.1,r*P.2)

theorem scale_pass (R:0<r) : Pass (r*m) t (r*c) (scale r P) ↔ Pass m t c P := by
  rw [Pass,Pass,scale,Nat.cast_mul]
  dsimp only
  rw [mul_left_comm t,←mul_add]
  exact ⟨Int.ModEq.mul_left_cancel' (Int.natCast_ne_zero.mpr R.ne'),
    fun H=>H.mul_left'⟩

theorem scale_dvd (J:Pass (r*m) t c (scale r P)) : (r:ℤ)∣c:=by
  have B:=Int.ModEq.of_dvd (show (r:ℤ)∣↑(r*m:ℕ) by rw [Nat.cast_mul];exact dvd_mul_right _ _) J
  rw [scale,Int.modEq_iff_dvd] at B
  dsimp only at B
  convert dvd_sub B (dvd_mul_right (r:ℤ) (t*P.2-P.1)) using 1
  ring

def larger (r k:ℕ) (f:ι→Point) := Sum.elim (scale r ∘ f) (flat k)

noncomputable def addColumns (r m k:ℕ) (V:Finset ι) :=
  V.disjSum (spare r m ×ˢ (univ:Finset (Fin k)))

theorem inside (R:0<r) (M:0<m) (k:ℕ) (t c:ℤ) :
    (pick (r*m) (fun y=>t*y+r*c) (larger r k f) (addColumns r m k V)).card=
      (pick m (fun y=>t*y+c) f V).card:=by
  have B:pick (r*m) (fun y=>t*y+r*c) (scale r ∘ f) V=pick m (fun y=>t*y+c) f V:=by
    ext i
    rw [pick,pick,mem_filter,mem_filter]
    exact and_congr_right (fun _=>scale_pass R)
  rw [larger,addColumns,joint,card_disjSum,B,flat_pick,card_product,spare_count R M,
    ite_eq_left (dvd_mul_right _ _),zero_mul,add_zero]

theorem outside (R:0<r) (M:0<m) (k:ℕ) (t:ℤ) (L:¬(r:ℤ)∣c):
    (pick (r*m) (fun y=>t*y+c) (larger r k f) (addColumns r m k V)).card=k :=by
  have B:pick (r*m) (fun y=>t*y+c) (scale r ∘ f) V=∅:=by
    apply eq_empty_of_forall_notMem
    intro i I
    exact L (scale_dvd (m:=m) (t:=t) (P:=f i) (mem_filter.mp I).2)
  rw [larger,addColumns,joint,card_disjSum,B,flat_pick,card_product,spare_count R M,
    ite_eq_right L,one_mul,card_univ,Fintype.card_fin,card_empty,zero_add]

theorem larger_size (R:0<r) (m k:ℕ) (V:Finset ι) :
    (addColumns r m k V).card + m*k=V.card+(r*m)*k:=by
  rw [addColumns,card_disjSum,card_product,card_univ,Fintype.card_fin,add_assoc,
    ←add_mul,spare_card R]

end Torus.Projection.Energy.Fill
