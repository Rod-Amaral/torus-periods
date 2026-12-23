import TorusFiveArborBranchRayMomentSlope
namespace Torus.Pencil.Arbor.Depth.BranchRay.Moment
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Arbor.Depth.Sector Torus.Pencil.Arbor.Depth.BranchRay
variable {p a b j k t d h s n x y q w v : ℕ} [Fact p.Prime] {z g:ℕ→ℤ}
local notation "F" => ZMod p
variable {i l r u o : ZMod p} {U V:Finset ℕ}
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {σ:ℕ→ℕ}
variable {f:ℕ→ZMod p} {v₁ v₂:ZMod p}
open Torus.Pencil.Arbor.Depth.Reciprocal
variable {e c q' w' : ℕ} {X Z:ℤ}


noncomputable def slice (r:F) (d x:ℕ) (z:ℕ→ℤ) (V:Finset ℕ):Finset ℕ:=
  V.filter (fun y=>Meets p d r.val z x y 2)

theorem lift_view (H:Free p (b+1) n z) (P:Facing p (b+1) d r z V U) (R:r≠0)
    (L:2≤b) (D:(q:F)=r) (A:y∈V) (W:w∈U) (M:Meets p d q z y w 2)
    (G:∀s∈V,(p:ℤ)^1∣(s:ℤ)-y):
    (V.filter (fun v=>Meets p d q z y v 3)).card=p^(b+1-3):=by
  obtain ⟨φ,_,_,B⟩:=Sheaf.reorder H P (by omega) R W
  have E:Meets p d (φ y) z y w 3:=trim (B _ A) (by omega)
  have T:=Sector.precise (P.hits _ A _ W).1 M (trim (B _ A) (by omega:2≤b+1))
  have I:(p:ℤ)^2∣(q:ℤ)-φ y:=by rw [←neg_sub (φ y:ℤ),dvd_neg];exact T
  have N:(p:ℤ)∣(q:ℤ)-φ y:=dvd_trans (dvd_pow_self _ (by decide:2≠0)) I
  rw [←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,Int.cast_natCast,D] at N
  rw [←Sheaf.view H P R (by omega:0<3) (by omega) W E N]
  exact congrArg Finset.card (filter_congr (fun v Y=>⟨fun B=>Sheaf.alter B (G v Y) T rfl,
    fun B=>Sheaf.alter B (G v Y) I rfl⟩))

theorem fibre (H:Free p (b+1) n z) (P:Facing p (b+1) d r z V U) (R:r≠0)
    (L:2≤b) (_A:x∈V) (G:∀y∈V,(p:ℤ)^1∣(y:ℤ)-x)
    (W:w∈U) (M:Meets p d (put r t) z x w 2) (Y:y∈slice r d x z V):
    ((slice r d x z V).filter (fun v=>digit p d (put r t) z x v=digit p d (put r t) z x y)).card=
      p^(b+1-3):=by
  have X₀ (s:ℕ) (S:s∈V):Meets p d r.val z x s 2 ↔ Meets p d (put r t) z x s 2:=
    change _ (G s S) (ZMod.natCast_zmod_val r)
  obtain ⟨D,E⟩:=mem_filter.mp Y
  have K:=(X₀ y D).mp E
  have J:∀s∈V,(p:ℤ)^1∣(s:ℤ)-y:=fun s S=>by
    rw [←sub_sub_sub_cancel_right (s:ℤ) y x]
    exact dvd_sub (G s S) (G y D)
  rw [←lift_view H P R L (put_cast _ _) D W (K.flip.trans M) J,slice,filter_filter]
  apply congrArg Finset.card
  apply filter_congr
  intro v V₁
  rw [X₀ _ V₁]
  exact ⟨fun ⟨Q,B⟩=>(detect K Q).mp B,fun Z=>
    let T:=K.trans (trim Z (by decide:2≤3))
    ⟨T,(detect K T).mpr Z⟩⟩

end Torus.Pencil.Arbor.Depth.BranchRay.Moment
