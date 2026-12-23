import TorusFiveArborWaveMeasure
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

theorem present_iff : Present 3 a f u ↔ 0<groupSize 3 a f u:=by
  simp [Present,groupSize,card_pos,Finset.Nonempty]

theorem balance (f:ℕ→F) (a:ℕ):∑u:F,groupSize 3 a f u=3^a:=by
  unfold groupSize
  simp only [card_filter]
  rw [sum_comm]
  simp

theorem Micro.translate (G:Micro b z C) (T:Tint 3 3 2 z f)
    (P:0<groupSize 3 3 f u):
    ∃g v,Tint 3 3 2 z g ∧ g 0=0 ∧ groupSize 3 3 g v=groupSize 3 3 f u ∧
      (∀i:F,groupSize 3 2 (g ∘ put i) v=groupSize 3 2 (f ∘ put i) u) ∧
      ∀x<27,g x=v ↔ f x=u:=by
  obtain ⟨K,_⟩:=Globe.first G.height G.valid G.alive G.level
  obtain ⟨g,Z,J⟩:=colored K
  obtain ⟨j,U,R⟩:=present_iff.mpr P
  have B (x:ℕ) (X:x<27):g x=g j ↔ f x=u:=by rw [←R,Z.diff X U,T.diff X U]
  refine ⟨g,g j,Z,J,?_,?_,B⟩
  · unfold groupSize
    congr 1
    exact filter_congr (fun _ X=>B _ (mem_range.mp X))
  intro i
  unfold groupSize
  congr 1
  exact filter_congr (fun _ X=>B _ (put_lt i (mem_range.mp X)))

theorem Micro.profile (G:Micro b z C) (T:Tint 3 3 2 z f) (P:0<groupSize 3 3 f u):
    groupSize 3 3 f u≤14 ∧ ∀i:F,4≤groupSize 3 2 (f ∘ put i) u ∧ groupSize 3 2 (f ∘ put i) u≤5:=by
  obtain ⟨g,v,U,J,L,R,_⟩:=G.translate T P
  constructor
  · rw [←L]
    by_cases Q:14≤groupSize 3 3 g v
    · exact (G.heavy U J Q).1.le
    omega
  intro i
  rw [←R,column U J C]
  rw [←L,measure U J C] at P
  exact (G.shape.2 v).resolve_left P.ne' i

theorem Micro.greatest (G:Micro b z C) (T:Tint 3 3 2 z f) (P:groupSize 3 3 f u=14):
    ∃x<27,f x=u ∧ 70≤∑w∈Allowed 3 (b+1),C x w.1 w.2:=by
  obtain ⟨g,v,U,J,L,_,R⟩:=G.translate T (by omega:0<groupSize 3 3 f u)
  obtain ⟨x,X,V,K⟩:=(G.heavy U J (by omega:14≤groupSize 3 3 g v)).2
  exact ⟨x,X,(R x X).mp V,K⟩

end Torus.Pencil.Arbor.Depth.Wave
