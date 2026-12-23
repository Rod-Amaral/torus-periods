import TorusFiveArborGlobeCost
namespace Torus.Pencil.Arbor.Depth.Globe
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Fuse Torus.Pencil.Fuse.Wing Torus.Pencil.Fuse.Arbor
variable {x y d a b t n j k s : ℕ} {z : ℕ→ℤ} {C:Policy 3}
local notation "F" => ZMod 3
variable {i l r h u o : ZMod 3}
open Torus.Chain.Divide
open Torus.Pencil.Fuse.Envelope
variable {f:ℕ→ZMod 3} {v w m:ZMod 3}
open Torus.Pencil.Fuse.Arbor.BranchRay
variable {M:Map'} {q e A B p P Q X Y:ℕ}
variable {S:F→Fin 24}


theorem peak_le {g:F→ℕ} (H:∀i,g i≤n):peak3 g≤n:=
  max_le (H 0) (max_le (H 1) (H 2))

theorem beam_le (W:fitsRow M p q n id):
    peakBeam M 1≤p ∧ peakBeam M 2≤q:=by
  constructor <;> apply peak_le <;> intro i <;> apply peak_le <;> intro u <;> split
  · omega
  · exact (W i u (by omega)).1
  · omega
  exact (W i u (by omega)).2.1

def Viable (M:Map') (p q X Y:ℕ):Prop :=
  X≤9 ∧ Y≤9 ∧ p≤9 ∧ q≤9 ∧ 12≤X+Y ∧ fitsRow M p q (54-X-Y-p-q) id ∧
  (15≤X+Y ∨ fitsRow M p q 27 id)

theorem basic (V:Viable M p q X Y) (H:0<points (M i u)):
    beam (loadMap M) i u 1≤p ∧ beam (loadMap M) i u 2≤q ∧
    X+Y+p+q+beam (loadMap M) i u 0+3*roomFor M p q i u≤54 ∧
    (15≤X+Y ∨ beam (loadMap M) i u 0+3*roomFor M p q i u≤27):=by
  obtain ⟨A,B,U,F₁,_,W,G⟩:=V
  obtain ⟨X₁,Y₁,D⟩:=W i u H
  refine ⟨X₁,Y₁,?_,G.imp_right (fun L=>(L i u H).2.2)⟩
  simp only [id] at D
  omega

theorem tight (V:Viable M p q X Y) (D:M=fun i=>saved (S i)) (high:Bool)
    (J:high=true→X+Y=18):rule M high:=by
  have V₀:=V
  obtain ⟨_,_,G,H,K,W,_⟩:=V₀
  obtain ⟨U,L⟩:=beam_le W
  refine ⟨U.trans G,L.trans H,?_⟩
  intro i u T R O
  have P₁:0<points (M i u):=by
    split at T
    · rw [T];decide
    omega
  have T₁:if high then M i u=112 else Large (M i u):=by
    split <;> split at T
    · exact T
    · contradiction
    · contradiction
    rw [D] at T ⊢
    exact (properties (S i)).2.1 u T
  obtain ⟨X₁,Y₁,A₁,B₁⟩:=basic V P₁
  have Z:=scalar high T₁ (eighteen S D i u) X₁ Y₁ G H R O K A₁
    (by split;exact J (by assumption);exact B₁)
  dsimp only
  exact Z.imp (fun Z=>by omega) fun Z=>⟨Z.1,Z.2.1,by omega⟩

theorem no_large (V:Viable M p q X Y) (D:M=fun i=>saved (S i)) (J:X+Y=18) (i:F):
    18≤(S i).val:=by
  by_contra! R
  obtain ⟨u,T⟩:=(properties (S i)).1 R
  have K:Large (M i u):=by rw [D];exact (properties _).2.1 u T
  have P₁:0<points (M i u):=by rw [D];exact lt_of_lt_of_le (by decide:0<5) T
  obtain ⟨X₁,Y₁,A₁,_⟩:=basic V P₁
  obtain ⟨_,_,G,H,_,_,_⟩:=V
  unfold roomFor slack at A₁
  have U:=eighteen S D i u
  have W:=(large_ask K (by omega:(p-beam (loadMap M) i u 1)/3≤3)
    (by omega:(q-beam (loadMap M) i u 2)/3≤3)).1
  omega

end Torus.Pencil.Arbor.Depth.Globe
