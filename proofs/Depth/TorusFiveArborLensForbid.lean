import TorusFiveArborLensOptions
namespace Torus.Pencil.Arbor.Depth.Lens
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
open Torus.Pencil.Arbor.Depth.Trine
open Torus.Pencil.Arbor.Depth.Halves
variable {p s : ℕ} [Fact p.Prime] {U : Finset ℕ}
open Torus.Pencil.Arbor.Depth.Sector
open Torus.Pencil.Arbor.Depth.Canopy
open Torus.Pencil.Arbor.Depth.BranchRay
variable {w w' q' h e : ℕ}

theorem shadow (L:Lip 3 z) (T:Tint 3 (k+t+1) t z f)
    (G:∀i:F,Gain (k+t) D (child z i) (f ∘ put i) A) (H:d<D)
    (X:x<3^(k+t+1)) (C:f x=A) (Y:y<3^(k+t+1))
    (Q:(↑(3:ℕ):ℤ)^(t+1)∣(y:ℤ)-x):
    (↑(3:ℕ):ℤ)^(t+1+d)∣z y-z x:=by
  by_cases K:t+1≤k+t
  · have V:f y=A:=((T.diff X Y).mpr (L Q)).symm.trans C
    exact (pow_dvd_pow _ (Nat.add_le_add_left H.le _)).trans
      (row_gain L G X Y C V (Nat.succ_pos t) K Q)
  have E:k=0:=by omega
  rw [←Nat.cast_pow,←Int.modEq_iff_dvd,Int.natCast_modEq_iff] at Q
  rw [E,zero_add] at X Y
  rw [Q.eq_of_lt_of_lt X Y,sub_self];exact dvd_zero _

theorem forbidden (L:Lip 3 z) (T:Tint 3 (k+t+1) t z f)
    (G:∀i:F,Gain (k+t) D (child z i) (f ∘ put i) A) (H:d<D)
    (X:x<3^(k+t+1)) (C:f x=A) (Y:y<3^(k+t+1)) (N:¬(3:ℤ)∣(y:ℤ)-x)
    (K:Bound 3 (k+t+1) d q (t+1) z x):
    ¬fits 3 (t+1) d q ((y:ℤ)-x) (z y-z x):=by
  intro F₁
  let S:=(range (3^(k+t+1))).filter fun v:ℕ=>(↑(3:ℕ):ℤ)^(t+1)∣(v:ℤ)-x
  have P:S.card=3^k:=by
    unfold S
    rw [Torus.Tree.residue_size (p:=3) (by omega:t+1≤k+t+1),show k+t+1-(t+1)=k by omega]
  have B:y∉S:=fun V=>N ((dvd_pow_self _ (Nat.succ_ne_zero t)).trans (mem_filter.mp V).2)
  have U:insert y S⊆range (3^(k+t+1)):=insert_subset (mem_range.mpr Y) (filter_subset _ _)
  have V:=K 0 (by omega) _ U (by
    intro w W
    refine ⟨by simp,?_⟩
    rw [zero_add]
    rcases mem_insert.mp W with rfl|W
    · exact F₁
    obtain ⟨Z,Q⟩:=mem_filter.mp W
    have I:=shadow L T G H X C (mem_range.mp Z) Q
    rw [fits,Int.modEq_iff_dvd]
    apply dvd_sub _ I
    rw [add_comm (t+1) d,pow_add,mul_assoc]
    exact mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_right Q _))
  rw [card_insert_of_notMem B,P,show k+t+1-(0+(t+1))=k by omega] at V
  omega
end Torus.Pencil.Arbor.Depth.Lens
