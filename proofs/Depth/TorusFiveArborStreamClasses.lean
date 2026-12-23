import TorusFiveArborStreamPanel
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

theorem Cheap.eight (E:Cheap (a+4) b z) (H:Feasible 3 (a+5) (a+5+(b+1)) z)
    (Q:¬Quiet 3 (a+5) z) (P₁:¬Active (root 3 z)):
    ∃i j c:F,∀l t:F,(l,t)≠(i,j)→Trio.color z l t=c:=by
  obtain ⟨α,β,D⟩:=data_of H
  obtain ⟨i,R⟩:=(E.fair H Q P₁ D).ordered
  obtain ⟨t,u,N,J,K⟩:=D.twins i
  obtain ⟨j,_,_,V⟩:=Trio.unused N
  refine ⟨i,j,α 0,?_⟩
  intro l o O
  by_cases L:l=i
  · subst l
    rcases V o (fun A=>O (by rw [A])) with rfl|rfl
    · exact K.trans (R i).1
    exact (J.trans K).trans (R i).1
  have B:α l=β l:=(R l).1.trans ((R l).2 L).symm
  exact ((D.equal l).mp B o).trans (R l).1

theorem Cheap.residues (E:Cheap (a+4) b z) (H:Feasible 3 (a+5) (a+5+(b+1)) z)
    (Q:¬Quiet 3 (a+5) z) (P₁:¬Active (root 3 z)):
    ∃i j:F,∃v:ℤ,∀l t:F,(l,t)≠(i,j)→∀x:ℕ,z (put l (put t x))≡v [ZMOD 9]:=by
  obtain ⟨i,j,c,m⟩:=E.eight H Q P₁
  refine ⟨i,j,(root 3 z 0).val+3*(c.val:ℤ),?_⟩
  intro l t ne x
  have E:root 3 z l=root 3 z 0:=Classical.byContradiction fun g=>P₁ ⟨l,0,g⟩
  have w:child z l (put t x)≡c.val [ZMOD (3:ℕ)] := by
    rw [←ZMod.intCast_eq_intCast_iff,residue (Lip.sub H.lip l),Int.cast_natCast,
      ZMod.natCast_zmod_val]
    exact m l t ne
  rw [digit_div H.lip l,E]
  exact ((Int.ModEq.mul_left' (c:=(3:ℤ)) w).add_left _)


theorem first (L:Lip 3 z) (P₁:¬Active (root 3 z)):Prefix 3 (a+1) 1 z:=by
  intro x X y Y
  obtain ⟨i,x,_,rfl⟩:=breakdown X
  obtain ⟨l,y,_,rfl⟩:=breakdown Y
  rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,residue L,residue L]
  exact Classical.byContradiction (fun U=>P₁ ⟨i,l,U⟩)

theorem Cheap.prefix (E:Cheap (a+3) b z) (H:Feasible 3 (a+4) (a+4+(b+1)) z)
    (Q:¬Quiet 3 (a+4) z) (P₁:¬Active (root 3 z)) (R:r≠0) (W:Loose (a+3) z r):
    Prefix 3 (a+4) (a+1) z:=by
  induction a generalizing z with
  | zero=>exact first H.lip P₁
  | succ a ih=>
    obtain ⟨α,β,D⟩:=data_of H
    rcases D.cases H P₁ R W with I|S
    · have V:=E.modest.live H Q P₁
      apply H.live_join P₁ V
      intro i
      rw [show a+1+4+(b+1)=a+4+(b+1)+1 by omega] at H
      exact ih (E.down H.lip i) (H.restrict i) (V i)
        (D.mute (a:=a) H.lip P₁ I i).1 (W.sub H.lip i)
    obtain ⟨x,X,U⟩:=price_wide (a:=a) D H P₁ S
    have V:=E x X
    rw [show a+1+3=a+4 by omega,pow_add] at V
    norm_num only at V
    rw [show a+1+3+1=a+5 by omega] at V
    omega

end Torus.Pencil.Arbor.Depth.Stream
