import TorusFiveArborWaveProfile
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

def dist (s:Fin 6) : F→ℕ:=Wing.row ((sixOrders 0 13 14)[s.val]'s.isLt)

theorem row_dist {g:F→ℕ} (Z:∑u:F,g u=27)
    (Q:∀u:F,0<g u→12≤g u ∧ g u≤14):∃s:Fin 6,g=dist s:=by
  rw [Wing.sum3 _ 0,zero_add,show (0:F)-1=2 by decide] at Z
  have K:=Q 0
  have W:=Q 1
  have R:=Q 2
  have D:g 0=0 ∧ g 1=13 ∧ g 2=14 ∨ g 0=0 ∧ g 1=14 ∧ g 2=13 ∨
    g 0=13 ∧ g 1=0 ∧ g 2=14 ∨ g 0=13 ∧ g 1=14 ∧ g 2=0 ∨
    g 0=14 ∧ g 1=0 ∧ g 2=13 ∨ g 0=14 ∧ g 1=13 ∧ g 2=0:=by
    rcases (show g 0=0 ∨ g 0=13 ∨ g 0=14 by omega) with J|J|J
    · by_cases W₁:g 1=13
      · left;exact ⟨J,W₁,by omega⟩
      right;left;exact ⟨J,by omega,by omega⟩
    · right;right
      by_cases W₁:g 1=0
      · left;exact ⟨J,W₁,by omega⟩
      right;left;exact ⟨J,by omega,by omega⟩
    right;right;right;right
    by_cases W₁:g 1=0
    · left;exact ⟨J,W₁,by omega⟩
    right;exact ⟨J,by omega,by omega⟩
  have E (s:Fin 6) (A:g 0=dist s 0) (B:g 1=dist s 1) (C:g 2=dist s 2):
      ∃s:Fin 6,g=dist s:=by
    refine ⟨s,?_⟩
    funext u
    rcases Trio.cases3 u with rfl|rfl|rfl <;> assumption
  rcases D with ⟨A,B,C⟩|⟨A,B,C⟩|⟨A,B,C⟩|⟨A,B,C⟩|⟨A,B,C⟩|⟨A,B,C⟩
  · exact E 0 A B C
  · exact E 1 A B C
  · exact E 2 A B C
  · exact E 3 A B C
  · exact E 4 A B C
  exact E 5 A B C

theorem Micro.distinct (G:Micro b z C) (T:Tint 3 3 2 z f):
    ∃s:Fin 6,groupSize 3 3 f=dist s:=by
  apply row_dist (balance f 3)
  intro u P
  obtain ⟨K,U⟩:=G.profile T P
  refine ⟨?_,K⟩
  rw [Duet.sizes,Wing.sum3 _ 0]
  have:=U 0
  have:=U (0+1)
  have:=U (0-1)
  omega

def pass (M:Map') :Prop :=
  ∀i u r:F,0<M i u→ r≠0→ beam M i u r≤27
def conflict (M:Map'):Prop:=
  ∃i u w:F,M i u=14 ∧ u≠w ∧
    (∀j:F,j≠i→9<M j w) ∧
    ∃r:F,r≠0 ∧ ∃l v:F,0<M l v ∧ beam M i u r<beam M l v r

instance (M:Map'):Decidable (pass M):=by unfold pass;infer_instance
instance (M:Map'):Decidable (conflict M):=by unfold conflict;infer_instance

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxSize 5000 in
theorem test : ∀a b c:Fin 6,
    let M:=fun i:F=>if i=0 then dist a else if i=1 then dist b else dist c
    pass M → conflict M:=by decide +kernel

theorem clash (G:∀i:F,∃s:Fin 6,M i=dist s) (V:pass M):conflict M:=by
  choose s W using G
  have K:M=fun i:F=>if i=0 then dist (s 0) else if i=1 then dist (s 1) else dist (s 2):=by
    funext i
    rw [W]
    rcases Trio.cases3 i with rfl|rfl|rfl <;> rfl
  rw [K] at V ⊢
  exact test _ _ _ V

end Torus.Pencil.Arbor.Depth.Wave
