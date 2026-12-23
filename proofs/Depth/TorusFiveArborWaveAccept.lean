import TorusFiveArborWaveRule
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

theorem screened (D:M=fun i=>saved (S i)) (H:fitsRow M p q (54-X-Y-p-q) id)
    (U:p≤9) (V:q≤9) (J:X+Y≤14) (L:12≤X+Y):possible M:=by
  obtain ⟨O,R⟩:=beam_le H
  refine ⟨O.trans U,R.trans V,?_⟩
  intro i u T N Y₁
  obtain ⟨I,K,A₁⟩:=H i u (by omega)
  have Z:Large (M i u):=by
    rw [D] at T ⊢
    exact (properties _).2.1 u T
  have P₁:=eighteen S D i u
  unfold roomFor slack at A₁
  simp only [id] at A₁
  have W:=(large_ask Z (by omega:(p-beam (loadMap M) i u 1)/3≤3)
    (by omega:(q-beam (loadMap M) i u 2)/3≤3)).2 (by omega) (by omega)
  omega

theorem summary27 (H:Feasible 3 3 (b+4) z) (E:Account 3 3 b 2 z C)
    (Q:¬Quiet 3 3 z) (B:3≤b):
    options (panel z C 1) ∧ C 0 2 1≤7 ∧ C 0 2 2≤7 ∧
    5≤C 0 2 1 ∧ 5≤C 0 2 2 ∧ C 0 1 1+C 0 1 2+C 0 2 1+C 0 2 2≤25:=by
  obtain ⟨_,X,Y⟩:=low H E Q B
  obtain ⟨_,A,L,J⟩:=Globe.front B H E Q
  have U:=padding H.lip E
  have W:=row_two U X Y B
  have K:=low_cap E (by omega:2≤b) one_ne_zero
  have F₁:=low_cap E (by omega:2≤b) (by decide:(2:F)≠0)
  choose S P G using classify H E Q B
  have D:=funext G
  have Z:=screened D W K F₁ J (by omega)
  have R:options (panel z C 1):=by
    have I (i:F):(S i).val<12:=by have:=P i;omega
    let l (i:F):Fin 12:=⟨(S i).val,I i⟩
    rw [D,match_grid] at Z ⊢
    exact table (l 0) (l 1) (l 2) Z
  refine ⟨R,?_⟩
  obtain ⟨R₁,R₂,_,i,u,T,N,Y₁,O,O₁,O₂⟩:=R
  obtain ⟨P₁,P₂⟩:=beam_le W
  obtain ⟨I,V,A₁⟩:=W i u (by omega)
  have M:Large (panel z C 1 i u):=by
    rw [D] at T ⊢
    exact (properties _).2.1 u T
  have D₁:=eighteen S D i u
  unfold roomFor slack at A₁
  simp only [id] at A₁
  have W₁:=(large_ask M (by omega:(C 0 2 1-beam (loadMap (panel z C 1)) i u 1)/3≤3)
    (by omega:(C 0 2 2-beam (loadMap (panel z C 1)) i u 2)/3≤3)).2 (by omega) (by omega)
  omega

end Torus.Pencil.Arbor.Depth.Wave
