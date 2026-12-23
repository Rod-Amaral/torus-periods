import TorusFiveArborTrinePass
namespace Torus.Pencil.Arbor.Depth.Trine
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
variable {C I J K L:ZMod 3}

theorem Slim.solid (U:Slim a d q z f A r) (R:r≠0) (E:Barren 3 D k a n z) (P:d<D)
    (V:∀u,d<u → u<D → RoomAt 3 a u z f A) (S:Solid 3 (a+1) f A)
    (J:2*q<3^a):False:=by
  have L:Prefix 3 (a+1) d z:=fun _ X _ Y=>U.agree _ X (S _ X) _ Y (S _ Y)
  apply E.reject (t:=d) (k:=D-(d+1)) (by omega) L (r:=r) R
  · apply L.gap E.good.lip
    intro x X
    have :=U.bound x X (S _ X)
    omega
  intro v W
  exact (V _ (by omega) (by omega)).fill S

theorem Slim.beyond (U:Slim (m+1) d q z f A r) (R:r≠0)
    (E:Barren 3 D (t+1) (m+1) (n+1) z)
    (O:OpenLevels 3 (m+1) (t+1) D z f A) (J:t+1<d) (W:d<D)
    (big:4*q<groupSize 3 (m+1) (f ∘ put i) A):Beyond 3 (m+1) f i A:=by
  by_contra C
  unfold Beyond at C
  push Not at C
  have L:i+1≠i:=by simp
  have V:Solid 3 (m+1) (f ∘ put (i+1)) A:=C _ L
  have X:=big.trans_le group_le
  have M (k:F):q<groupSize 3 (m+1) (f ∘ put k) A:=by
    by_cases P:k=i
    · subst k;omega
    have Z:Solid 3 (m+1) (f ∘ put k) A:=C _ P
    rw [solidTotal Z];omega
  have K:=U.pass E.good.lip (show 3*q<groupSize 3 (m+1) (f ∘ put i) A by omega) L
    (by rw [solidTotal V];omega) M (i+1)
  rw [pow_succ'] at X
  exact K.solid R (E.down _) W (fun j Y Z=>(O j (by omega) Z).down E.good.lip _) V (by omega)

theorem restart (H:Feasible 3 (m+2) n z) (T:Tint 3 (m+2) d z f)
    (L:l≠i) (N:B≠A) (Q:away 3 (m+1) (f ∘ put l) B≤q):
    ∃r:F,r≠0 ∧ Slim m d (q/3) (child z i) (f ∘ put i) A r:=by
  let r:=(B-A)/(l-i)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr N) (sub_ne_zero.mpr L)
  refine ⟨r,R,?_,?_⟩
  · intro x X U w Z V
    have P:=(T.diff (put_lt i X) (put_lt i Z)).mp (U.trans V.symm)
    rw [dy H.lip,pow_succ'] at P
    exact (mul_dvd_mul_iff_left (by decide:(3:ℤ)≠0)).mp P
  intro x X U
  have K:=T.count (i:=i) X U L (show B-A=r*(l-i) from (div_mul_cancel₀ _ (sub_ne_zero.mpr L)).symm)
  have W:mass 3 (m+1) d z i x r l≤cross (m+1) d r z i x:=
    single_le_sum (f:=mass 3 (m+1) d z i x r) (fun _ _=>Nat.zero_le _) (mem_univ l)
  have Y:=load_any (d:=d) H.free (put_lt i X) R
  rw [load_step H.lip] at Y
  have :=away_sum 3 (m+1) (f ∘ put l) B
  omega
end Torus.Pencil.Arbor.Depth.Trine
