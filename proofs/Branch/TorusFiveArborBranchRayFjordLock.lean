import TorusFiveArborBranchRayFjordCross
namespace Torus.Pencil.Arbor.Depth.BranchRay.Fjord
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
variable {w w' q' : ℕ}
variable {e h h' o:ZMod 3}
open Torus.Pencil.Arbor.Depth.Canopy
open Torus.PrimeBudget
variable {R : ℕ}
variable {u₁ u₂ : ℕ}
open Torus.Pencil.Arbor.Depth.Quorum
open Torus.Pencil.Arbor.Depth.Chord
variable {l' C U₀ V₀:F} {N J₀ M M₀ b' x' y':ℕ}
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 5000
variable {V:Finset ℕ}
variable {L:F→Quorum.Poll} {D₀:Quorum.Poll}
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
open Torus.Pencil.Arbor.Depth.BranchRay.Zebra
variable {M₁:F→F→ℕ}
open Torus.Chain.Canopy.Last
open Torus.Pencil.Arbor.Depth.BranchRay.Fern
open Torus.Pencil.Arbor.Depth.BranchRay.Thicket
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.Jetty
variable {κ:F→F}
open Torus.Pencil.Arbor.Depth.BranchRay.Frost
open Torus.Pencil.Arbor.Depth.BranchRay.Floe
open Torus.Pencil.Arbor.Depth.BranchRay.Ice
open Torus.Pencil.Arbor.Depth.BranchRay.Rime
variable {u₀ v₀:ℤ} {I J O α β γ:F}
open Torus.Pencil.Arbor.Depth.Caravan
open Torus.Pencil.Arbor.Depth.Porch
variable {h₀ h₁:F}
open Torus.Pencil.Arbor.Depth.BranchRay.Frostline
open Torus.Pencil.Arbor.Depth.BranchRay.Pure
variable {σ:ℕ→ℕ} {Z:ℕ→ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Firth
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ m₁ m₂ m₃:ℕ}
open Torus.Pencil.Arbor.Depth.BranchRay.Fen

theorem lock (G:Atlas z f A B C) (i l:F)
    (I:o≠h) (J:o≠h') (K:h≠h')
    (S:matrix (localf f i l) 3 h A=15) (T:matrix (localf f i l) 3 h' A=15)
    (P:PartialPrefix 3 4 d (localz z i l) (localf f i l) A) (U:2<d) (W:d<5):
    PartialPrefix 3 4 (d+1) (localz z i l) (localf f i l) A:=by
  have H:Lip 3 (localz z i l):=((G.grid.down i).down l).good.lip
  have V:=across G i l
  have Q (u:F):∃b:F,stripe 3 (localf f i l) (tint 3 d (localz z i l)) A u b=
      matrix (localf f i l) 3 u A:=by
    apply stripe_whole H
    · exact fun _ X C _ Y D=>(pow_dvd_pow _ W.le).trans (G.plain_agree i l (G.noPeak i l) u _ X C _ Y D)
    have :=rows G i l u
    omega
  choose b L using Q
  have R (u:F):Fixed 3 d (localz z i l) (localf f i l) A u (b u):=
    fun _ X C=>stripe_eq (L u) X C
  have M:0<stripe 3 (localf f i l) (tint 3 d (localz z i l)) A o (b o):=by
    rw [L];have :=rows G i l o;omega
  obtain ⟨x,X,E,D⟩:=stripe_point M
  have Y (u:F):b u=b o:=by
    rcases (show ∀i h l u:F,i≠h→i≠l→h≠l→u=i ∨ u=h ∨ u=l by decide) o h h' u I J K with rfl|rfl|rfl
    · rfl
    · exact (V.same H P U W I J K S T X E (R _)).trans D
    exact (V.same H P U W J I K.symm T S X E (R _)).trans D
  intro u U₀ F₁ w W₀ F₂
  obtain ⟨j,u,U₁,rfl⟩:=breakdown U₀
  obtain ⟨k,w,W₁,rfl⟩:=breakdown W₀
  exact equal_tint (P _ U₀ F₁ _ W₀ F₂)
    (((R j _ U₁ F₁).trans (Y j)).trans ((R k _ W₁ F₂).trans (Y k)).symm).symm

theorem thirteen (G:Atlas z f A B C) (i l:F):groupSize 3 3 (localf f i l) A≤13:=by
  by_contra! L
  have E:groupSize 3 4 (localf f i l) A=3^1*groupSize 3 3 (localf f i l) A:=
    ((G.grid.down i).down l).full A
  have Q:42≤groupSize 3 4 (localf f i l) A:=by norm_num at E;omega
  obtain ⟨o,h,h',I,J,K,S,T⟩:∃o h h':F,o≠h ∧ o≠h' ∧ h≠h' ∧
      matrix (localf f i l) 3 h A=15 ∧ matrix (localf f i l) 3 h' A=15:=by
    have :=rows G i l 0;have :=rows G i l 1;have :=rows G i l 2
    rw [sizes,sum3] at Q
    by_cases U:matrix (localf f i l) 3 0 A=15
    · by_cases V:matrix (localf f i l) 3 1 A=15
      · exact ⟨2,0,1,by decide,by decide,by decide,U,V⟩
      exact ⟨1,0,2,by decide,by decide,by decide,U,by unfold matrix at *;omega⟩
    exact ⟨0,1,2,by decide,by decide,by decide,by unfold matrix at *;omega,by unfold matrix at *;omega⟩
  have P:=lock G i l I J K S T (agree_digit ((G.grid.down i).down l).tint A)
    (by decide) (by decide)
  exact reject G i l Q S (lock G i l I J K S T P (by decide) (by decide))

end Torus.Pencil.Arbor.Depth.BranchRay.Fjord
