import TorusFiveArborWaveConflict
namespace Torus.Pencil.Arbor.Depth.Wave
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Fuse Torus.Pencil.Fuse.Wing Torus.Pencil.Fuse.Arbor
variable {x y d a b t n j k s : ℕ} {z : ℕ→ℤ} {C:Policy 3}
local notation "F" => ZMod 3
variable {i l r h u o : ZMod 3}
open Torus.Pencil.Fuse.Envelope
variable {f:ℕ→ZMod 3} {v w m:ZMod 3}
open Torus.Pencil.Fuse.Arbor.BranchRay
variable {M:Map'} {q e A B p P Q X Y:ℕ}
variable {S:F→Fin 24}
open Torus.Pencil.Arbor.Depth.Globe
open Torus.Pencil.Arbor.Depth.BranchRay.Early
variable {m₀:ℕ}
variable {p₀:ℕ} [Fact p₀.Prime] {ρ σ:ZMod p₀} {I O:ℤ}
variable {g:ℕ→ZMod 3}

def matrix (a:ℕ) (f:ℕ→F):Map':=fun i=>groupSize 3 a (f ∘ put i)

theorem mass_at (T:Tint 3 (a+1) d z f) (X:x<3^a)
    (J:f (put i x)=u) (N:l≠i) (R:v-u=r*(l-i)):
    Torus.Pencil.mass 3 a d z i x r l=groupSize 3 a (f ∘ put l) v:=by
  apply le_antisymm _ (T.count X J N R)
  unfold Torus.Pencil.mass
  rw [←card_filter]
  apply card_le_card
  intro y Y
  obtain ⟨Y,_,G⟩:=mem_filter.mp Y
  refine mem_filter.mpr ⟨Y,?_⟩
  rw [matchAt,show 0+1+d=d+1 by omega,mul_assoc] at G
  have K:=(T _ (put_lt i X) _ (put_lt l (mem_range.mp Y))).symm.trans G
  rw [pow_succ] at K
  have U:=Int.ModEq.mul_left_cancel' (pow_ne_zero _ (by decide:(↑(3:ℕ):ℤ)≠0)) K
  rw [←ZMod.intCast_eq_intCast_iff] at U
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast,ZMod.natCast_zmod_val,J,←R] at U
  exact sub_left_inj.mp U

theorem crossing_at (T:Tint 3 (a+1) d z f) (X:x<3^a)
    (J:f (put i x)=u) (r:F):
    cross a d r z i x=beam (matrix a f) i u r:=by
  change (∑l:F,Torus.Pencil.mass 3 a d z i x r l)=_
  have K:Torus.Pencil.mass 3 a d z i x r i=0:=by simp [Torus.Pencil.mass]
  rw [Wing.sum3 _ i,K,zero_add,mass_at (l:=i+1) (v:=u+r) T X J (by simp) (by ring),
    mass_at (l:=i-1) (v:=u-r) T X J (by simp) (by ring)]
  rfl

theorem capacity (H:Feasible 3 4 n z) (T:Tint 3 4 d z f):pass (matrix 3 f):=by
  intro i u r X R
  obtain ⟨x,L,P⟩:=present_iff.mpr (show 0<groupSize 3 3 (f ∘ put i) u from X)
  have D:=load_any (d:=d) H.free (put_lt i L) R
  rw [load_step H.lip,crossing_at T L P] at D
  exact (Nat.le_add_right _ _).trans D

end Torus.Pencil.Arbor.Depth.Wave
