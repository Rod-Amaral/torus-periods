import TorusFiveArborSheafView
namespace Torus.Pencil.Arbor.Depth.Sheaf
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
variable {e c : ℕ} {X Z:ℤ}

theorem reaches (H:Free p (b+1) n z) (P:Facing p (b+1) d r z V U) (R:r≠0)
    (K:0<k) (L:k≤b+1) (C:p^(k-1)≤Reciprocal.coverage p k U) (D:(q:F)=r) (A:x∈V):
    ∃w∈U,Meets p d q z x w k:=by
  cases k with
  | zero=>omega
  | succ a=>
    obtain ⟨G,B,Y,I⟩:=projected L (P.hits _ A) (fun _ J _ T _=>P.closed H R J T)
    have E:G=range (p^a):=eq_of_subset_of_card_le B (by rw [card_range];exact C.trans Y)
    obtain ⟨i,t,T,M⟩:=breakdown (Nat.mod_lt q (show 0<p^(a+1) from Nat.pow_pos (prime p).pos))
    have N:(p:ℤ)^(a+1)∣(q:ℤ)-put i t:=by
      rw [←M,←Nat.cast_pow,←Nat.modEq_iff_dvd]
      exact Nat.mod_modEq _ _
    have J:(p:ℤ)∣(q:ℤ)-put i t:=dvd_trans (dvd_pow_self _ (by omega:a+1≠0)) N
    rw [←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,Int.cast_natCast,
      put_cast,D] at J
    subst i
    obtain ⟨w,W,F₁⟩:=I t (E.symm ▸ mem_range.mpr T)
    exact ⟨w,W,alter F₁ (P.hits _ A _ W).1.1 N (by omega)⟩

theorem uniform (H:Free p (b+1) n z) (P:Facing p (b+1) d r z V U) (R:r≠0)
    (K:0<k) (L:k≤b) (C:p^(k-1)≤Reciprocal.coverage p k U) (D:(q:F)=r) (A:x∈V)
    (G:∀y∈V,(p:ℤ)^1∣(y:ℤ)-x) (S:k≤h) (J:h≤k+1):
    (V.filter (fun y=>Meets p d q z x y h)).card=p^(b+1-h):=by
  obtain ⟨w,W,M⟩:=reaches H P R K (by omega) C D A
  rcases Nat.eq_or_lt_of_le S with rfl|O
  · exact view H P R K (by omega) W M D
  obtain ⟨φ,_,_,B⟩:=reorder H P (by omega) R W
  have E:Meets p d (φ x) z x w h:=trim (B _ A) (by omega)
  have T:=precise (P.hits _ A _ W).1 M (trim (B _ A) (by omega:k≤b+1))
  have I:(p:ℤ)^k∣(q:ℤ)-φ x:=by rw [←neg_sub (φ x:ℤ),dvd_neg];exact T
  have N:(p:ℤ)∣(q:ℤ)-φ x:=dvd_trans (dvd_pow_self _ K.ne') I
  rw [←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,Int.cast_natCast,D] at N
  rw [←view H P R (by omega:0<h) (by omega) W E N]
  apply congrArg Finset.card
  exact filter_congr (fun y Y=>⟨fun B=>alter B (G y Y) T (by omega),
    fun B=>alter B (G y Y) I (by omega)⟩)

end Torus.Pencil.Arbor.Depth.Sheaf
