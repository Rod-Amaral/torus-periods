import TorusFiveArborWaveArrival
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
open Torus.Pencil.Arbor.Depth.Lens Torus.Pencil.Arbor.Depth.Canopy
open Torus.Pencil.Arbor.Depth.Sector

theorem pair_dist : ∀s:Fin 6,∀u:F,dist s u=14 → ∃v:F,
    u≠v ∧ dist s v=13 ∧ ∀w:F,0<dist s w→w=u ∨ w=v:=by decide +kernel

theorem Micro.loom (G:Micro b z C) (T:Tint 3 3 2 z f) (U:groupSize 3 3 f u=14):
    ∃v:F,u≠v ∧ Woven 0 u v 2 f:=by
  obtain ⟨s,R⟩:=G.distinct T
  have E:=pair_dist s u (by rw [←R];exact U)
  rw [←R] at E
  obtain ⟨v,N,L,P⟩:=E
  have A:Prefix 3 3 2 z:=(Globe.first G.height G.valid G.alive G.level).1
  refine ⟨v,N,?_⟩
  rw [Woven]
  refine ⟨?_,by simp⟩
  intro i
  rw [Woven]
  refine ⟨?_,fun _=>?_⟩
  · intro l
    rw [Woven]
    obtain ⟨w,o,K⟩:=live G.height G.valid G.alive G.level A i l
    have B₁:=root_iff ((T.down G.height.lip i).down (Lip.sub G.height.lip i) l) w o
    let h:=(f ∘ put i) ∘ put l
    have D:h w.val≠h o.val:=fun V=>K (B₁.mp V)
    have J (k:F):h k.val=u ∨ h k.val=v:=
      P _ (present_iff.mp ⟨_,put_lt i (put_lt l (Trio.val_lt k)),rfl⟩)
    have B₂:h w.val=u ∧ h o.val=v ∨ h w.val=v ∧ h o.val=u:=by
      have:=J w;have:=J o; grind
    rcases B₂ with V|V
    · exact ⟨present_iff.mp ⟨_,Trio.val_lt w,V.1⟩,present_iff.mp ⟨_,Trio.val_lt o,V.2⟩⟩
    exact ⟨present_iff.mp ⟨_,Trio.val_lt o,V.2⟩,present_iff.mp ⟨_,Trio.val_lt w,V.1⟩⟩
  exact ⟨((G.profile T (by omega:0<groupSize 3 3 f u)).2 i).1,
    ((G.profile T (by omega:0<groupSize 3 3 f v)).2 i).1⟩

theorem guard (H:Feasible 3 4 n z) (T:Tint 3 4 3 z f)
    (N:u≠w) (V:∀l:F,l≠i→9<groupSize 3 3 (f ∘ put l) w):
    Lens.Safe 2 2 4 (child z i) (f ∘ put i) u:=by
  have K:=Lens.root 3 3 z f u
  have Q (l:F) (L:l≠i):Present 3 3 (f ∘ put l) w:=
    present_iff.mpr (lt_trans (by decide:0<9) (V l L))
  constructor
  · apply K.shield.down H T
    exact Visible.of_common N Q
  · obtain ⟨y,Y,D⟩:=Q (i+1) (by simp)
    exact K.openAt.step H T ⟨i+1,by simp,y,Y,fun Z=>N (Z.symm.trans D)⟩
  exact K.many.down H T N (fun _ l W=>V l W) (by decide)

theorem inside (H:Feasible 3 4 n z) (T:Tint 3 4 3 z f)
    (G:Micro b (child z i) C) (A:groupSize 3 3 (f ∘ put i) u=14)
    (N:u≠w) (V:∀l:F,l≠i→9<groupSize 3 3 (f ∘ put l) w):
    Gain 3 4 (child z i) (f ∘ put i) u:=by
  have B:=T.down H.lip i
  obtain ⟨v,O,S⟩:=G.loom B A
  exact S.gain O G.height B (guard H T N V) (by decide)

end Torus.Pencil.Arbor.Depth.Wave
