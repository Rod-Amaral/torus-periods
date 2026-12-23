import TorusFiveArborStreamPeaks
namespace Torus.Pencil.Arbor.Depth.Stream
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
open Torus.Pencil.Arbor.Depth.Lens Torus.Pencil.Arbor.Depth.Canopy
open Torus.Pencil.Arbor.Depth.Sector
open Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Arbor.Depth.Wave
variable {c e₀ j₀ t₀ r₀:ZMod 3} {α β:F→F}

theorem local_zero (D:Data z α β) (H:Feasible 3 (a+3) n z) (P₁:¬Active (root 3 z))
    (I:Active (root 3 (child z i))) (R:r≠0)
    (J:0<cross 1 1 r z i j₀.val) (x:ℕ):gap (a+2) 1 r (child z i) (put j₀ x)=0:=by
  apply Nat.eq_zero_of_le_zero
  apply gap_le
  intro y Y T
  have K:y/3<3^(a+1):=(Nat.div_lt_iff_lt_mul (by decide:0<3)).mpr (by rwa [←pow_succ])
  have E:Trio.color z i j₀=Trio.color z i (y:F):=by
    rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,residue (Lip.sub H.lip i)] at T
    rw [←put_self 3 y,residue (Lip.sub H.lip i)] at T
    exact T
  have L:cross 1 1 r z i (y:F).val≠0:=by
    rw [D.charge H.lip P₁,←E,←D.charge H.lip P₁]
    exact J.ne'
  rw [←put_self 3 y,no_internal (H.raise_height (Nat.le_add_right n 3)) P₁ R L I K]
  exact Nat.zero_le _

theorem ambivalent (D:Data z α β) (N:α i≠β i):
    Active (root 3 (child z i)):=by
  have P:0<chart α β i (α i):=by simp [chart,count]
  obtain ⟨j,J⟩:=(D.occupied i (α i)).mp P
  have L:¬∀k:F,Trio.color z i k=α i:=fun W=>N ((D.equal i).mpr W)
  obtain ⟨k,K⟩:=not_forall.mp L
  exact ⟨k,j,fun U=>K (U.trans J)⟩

def Cheap (a b:ℕ) (z:ℕ→ℤ):Prop:=
  ∀x<3^(a+1),9*waste 3 (a+1) b z x<28*3^a

theorem Cheap.down (E:Cheap (a+1) b z) (L:Lip 3 z) (i:F):
    Cheap a b (child z i):=by
  intro x X
  have K:=E _ (put_lt i X)
  rw [pow_succ'] at K
  have B:=waste_branch L i (a+1) b x
  omega

theorem Cheap.modest (E:Cheap a b z):Modest a b z:=by
  intro x X
  have:=E x X
  omega

theorem Cheap.paid (E:Cheap (a+4) b z) (H:Feasible 3 (a+5) (a+5+(b+1)) z)
    (D:Data z α β) (P₁:¬Active (root 3 z)) (N:α i≠β i) (R:r≠0)
    (G:0<beam (chart α β) i (α i) r) (Y:0<chart α β l v):
    beam (chart α β) l v r≤beam (chart α β) i (α i) r:=by
  by_contra! L
  obtain ⟨j,o,O,J,K⟩:=D.twins i
  obtain ⟨t,_,U⟩:=D.crossing H.lip P₁ Y r
  have B:=supported (a:=a+2) H
  have M:=ambivalent D N
  have A:0<cross 1 1 r z i j.val:=by rw [D.charge H.lip P₁,K];exact G
  have V:1≤cross 1 1 r z l t.val-cross 1 1 r z i j.val:=by
    rw [U,D.charge H.lip P₁,K];omega
  have H₁:Feasible 3 (a+3) (a+3+(b+1)) (child (child z i) j):=by
    rw [show a+5+(b+1)=a+3+(b+1)+1+1 by omega] at H
    exact (H.restrict i).restrict j
  obtain ⟨x,X,W⟩:=short_all H₁
  have T:=second_gap (a:=a+2) (H.raise_height (Nat.le_add_right _ 3)) P₁ R A.ne' M X l t
  have F₁:=le_trans (Nat.mul_le_mul_right _ V) T
  rw [one_mul,show a+2+1=a+3 by omega,show a+2+3=a+5 by omega] at F₁
  have X₁:=waste_active (H.restrict i) M O J X b
  rw [show a+3+1=a+4 by omega] at X₁
  have S₁:({(1,r)}:Finset (ℕ×F)) ⊆ Allowed 3 (b+1):=
    singleton_subset_iff.mpr (allowed_iff.mpr ⟨by omega,.inl R⟩)
  have Z:=waste_add (i:=i) (x:=put j x) (a:=a+4) H.lip S₁ (by
    intro w W
    rw [mem_singleton.mp W]
    exact local_zero D H P₁ M R A x)
  rw [sum_singleton] at Z
  change gap (a+5) 1 r z (put i (put j x))+3*waste 3 (a+4) b (child z i) (put j x)≤
    waste 3 (a+5) b z (put i (put j x)) at Z
  have U₁:=E _ (put_lt i (put_lt j X))
  rw [show a+4+1=a+5 by omega] at U₁
  rw [pow_add] at F₁ X₁ U₁
  norm_num only at F₁ X₁ U₁
  omega

end Torus.Pencil.Arbor.Depth.Stream
