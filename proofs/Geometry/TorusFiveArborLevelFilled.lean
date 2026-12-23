import TorusFiveArborLevelZoom
import TorusFiveForestWall
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

/-- Each direction has a full witness inside the same input class, whose
    output agrees with that of the anchor to at least D+k digits. -/
def Filled (p a D k:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (u:ℕ):Prop:=
  ∀r:ZMod p,r≠0 → ∃x<p^(a+1),(p:ℤ)^k ∣ (x:ℤ)-u ∧
    (p:ℤ)^(D+k) ∣ z x-z u ∧ load (a+1) D r z x=p^a

theorem Silent.filled (ha:0<a) (S:Silent p a D z) (H:Feasible p (a+1) n z)
    (tight:n≤heightIndex p (a+1)+D) (hu:u<p^(a+1)):Filled p a D 0 z u:=by
  have C:CanCut p a D z:=by
    intro t ht
    refine ⟨1,one_ne_zero,fun x hx=>?_⟩
    rw [S x hx t ht 1 one_ne_zero]
    exact Nat.pow_pos (prime p).pos
  have J:¬CanCut p a (D+1) z:=by
    intro K
    have:=Room.price ha H K
    omega
  have h:=Room.price ha H C
  have eq:n=heightIndex p (a+1)+D:=le_antisymm tight h
  subst n
  obtain ⟨w,_,v⟩:=C.strip H
  intro r R
  obtain ⟨x,hx,L⟩:=C.next J H R
  exact ⟨x,hx,by simp,⟨_,v _ hu _ hx⟩,L⟩

theorem Filled.up (H:Feasible p (a+2) n z)
    (G:Filled p a D k (child z i) u):Filled p (a+1) D (k+1) z (put i u):=by
  intro r R
  obtain ⟨x,hx,e,c,L⟩:=G r R
  refine ⟨put i x,put_lt i hx,?_,?_,le_antisymm (load_any H.free (put_lt i hx) R) ?_⟩
  · rw [dx,pow_succ'];exact mul_dvd_mul_left _ e
  · rw [dy H.lip,Nat.add_succ,pow_succ'];exact mul_dvd_mul_left _ c
  rw [load_step H.lip,L,pow_succ']
  omega

theorem Filled.extra (H:Feasible p (a+2) n z) (G:Filled p a D k (child z i) u)
    (li:l≠i) (hy:y<p^(a+1))
    (same:(p:ℤ)^D ∣ z (put l y)-z (put i u)) :
    (p:ℤ)^(D+1) ∣ z (put l y)-z (put i u) := by
  obtain ⟨c,e⟩ := same
  rw [e,pow_succ]
  apply mul_dvd_mul_left
  rw [←Int.modEq_zero_iff_dvd,←ZMod.intCast_eq_intCast_iff,Int.cast_zero]
  by_contra nz
  let r:F := (c:F)/(l-i)
  have nr : r≠0 := div_ne_zero nz (sub_ne_zero.mpr li)
  obtain ⟨v,hv,_,E,full⟩ := G r nr
  have same:(p:ℤ)^D∣child z i v-child z i u := (pow_dvd_pow _ (Nat.le_add_right D k)).trans E
  have g := load_any (d:=D) H.free (put_lt i hv) nr
  rw [load_step H.lip,full,pow_succ',←identical_cross H.lip same] at g
  apply no_match li hy (show cross (a+1) D r z i u=0 by omega)
  rw [matchAt,e,show 0+1+D=D+1 by omega,mul_assoc,pow_succ]
  apply Int.ModEq.mul_left'
  rw [←ZMod.intCast_eq_intCast_iff]
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast,ZMod.natCast_zmod_val]
  exact (div_mul_cancel₀ _ (sub_ne_zero.mpr li)).symm


theorem exact_shrink {v:ℤ} (e:Exact p (k+1) ((p:ℤ)*v)):Exact p k v:=by
  have ne:=Int.natCast_ne_zero.mpr (prime p).ne_zero
  rw [Exact,pow_succ' _ (k+1),pow_succ' _ k,Int.mul_dvd_mul_iff_left ne,
    Int.mul_dvd_mul_iff_left ne,←pow_succ'] at e
  exact e

#print axioms Filled.extra

end Depth

end Torus.Pencil.Arbor
