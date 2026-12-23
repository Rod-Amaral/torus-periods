import TorusFiveArborBranchRayTideSlope
namespace Torus.Pencil.Arbor.Depth.BranchRay.Tide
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

open Torus.Pencil.Arbor.Depth.BranchRay.Moment

theorem lift_view (H:Free p (b+1) n z) (P:Facing p (b+1) d r z V U) (R:r≠0)
    (L:j+1≤b) (D:(q:F)=r) (A:y∈V) (W:w∈U) (M:Meets p d q z y w (j+1))
    (G:∀s∈V,(p:ℤ)^1∣(s:ℤ)-y):
    (V.filter (fun v=>Meets p d q z y v (j+2))).card=p^(b+1-(j+2)):=by
  obtain ⟨φ,_,_,B⟩:=Sheaf.reorder H P (by omega) R W
  have E:Meets p d (φ y) z y w (j+2):=trim (B _ A) (by omega)
  have T:=Sector.precise (P.hits _ A _ W).1 M (trim (B _ A) (by omega:j+1≤b+1))
  have I:(p:ℤ)^(j+1)∣(q:ℤ)-φ y:=by rw [←neg_sub (φ y:ℤ),dvd_neg];exact T
  have N:(p:ℤ)∣(q:ℤ)-φ y:=dvd_trans (dvd_pow_self _ (by omega:j+1≠0)) I
  rw [←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,Int.cast_natCast,D] at N
  rw [←Sheaf.view H P R (by omega:0<j+2) (by omega) W E N]
  exact congrArg Finset.card (filter_congr (fun v Y=>⟨fun B=>Sheaf.alter B (G v Y) T (by omega),
    fun B=>Sheaf.alter B (G v Y) I (by omega)⟩))

noncomputable def panel (p d q j x:ℕ) (z:ℕ→ℤ) (V:Finset ℕ):Finset ℕ:=
  V.filter (fun y=>Meets p d q z x y (j+1))

theorem uniform (H:Free p (b+1) n z) (P:Facing p (b+1) d r z V U) (R:r≠0)
    (L:j+1≤b) (D:(q:F)=r) (_A:x∈V) (W:w∈U) (M:Meets p d q z x w (j+1))
    (G:∀s∈V,(p:ℤ)^1∣(s:ℤ)-x) (u:F):
    #((panel p d q j x z V).filter fun y=>trit p d q j z x y=u)=p^(b+1-(j+2)):=by
  apply Moment.equal
  · rw [ZMod.card,←pow_succ',show b+1-(j+2)+1=b+1-(j+1) by omega]
    exact Sheaf.view H P R (by omega) (by omega) W M D
  intro y Y
  obtain ⟨O,K⟩:=mem_filter.mp Y
  have J:∀s∈V,(p:ℤ)^1∣(s:ℤ)-y:=fun s S=>by
    rw [←sub_sub_sub_cancel_right (s:ℤ) y x]
    exact dvd_sub (G s S) (G y O)
  rw [←Tide.lift_view H P R L D O W (K.flip.trans M) J,panel,filter_filter]
  apply congrArg Finset.card
  apply filter_congr
  intro v _
  exact ⟨fun ⟨Q,B⟩=>(detect K Q).mp B,fun Z=>
    let T:=K.trans (trim Z (by omega:j+1≤j+2))
    ⟨T,(detect K T).mpr Z⟩⟩

end Torus.Pencil.Arbor.Depth.BranchRay.Tide
