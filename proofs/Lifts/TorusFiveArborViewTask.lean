import TorusFiveArborViewAxis
namespace Torus.Compression.Repair.Prune
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain Torus.Chain.Divide
open Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority
open Torus.Compression.Pivot.Majority.Rays
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {i j l:ι}
variable {R T U V X Y W:ℤ} {z w:ℕ→ℤ} {e t:ℕ} {σ:ι→κ}

namespace Switch
variable {x y o i₀ j₀ v u:ℕ} {S A₁ B₁:ℤ} {π:ℕ→ℕ}

namespace View

namespace Digit
open Torus.Decomposition
variable {F G B₀ B₁ X₀ Y₀:ℕ→ZMod p} {q:ZMod p} {P₀:Finset ℕ}

theorem Board.task (B:Board p a d z x F):Task p a d z x (write p a d z F):=by
  intro i I M
  have E:i∈members p a d z x:=member.mpr ⟨I,M⟩
  have P:=kept p a d z F
  refine ⟨P _ I,?_,?_,?_,?_⟩
  · intro S A
    have D:(S:ZMod p)∈views p a d z x:=
      mem_filter.mpr ⟨mem_univ _,S,active M A,rfl⟩
    obtain ⟨j,J,K⟩:=B.copy _ D _ E
    refine ⟨j,(echo_eq P I (member.mp J).1 (together E J)).mpr ?_⟩
    rwa [saved]
  · intro j J L V G
    have N:=(top (P.same I J V).2).mp G
    change last p a d (write p a d z F) i=last p a d (write p a d z F) j at N
    rw [saved] at N
    exact B.clear _ E _ (mem_next E J V) L N
  · intro j J L V S D A
    have N:=(axis_eq (P.same I J V)).mp D
    rw [saved] at N
    exact B.avoid _ ⟨S,M.transfer A,rfl⟩ _ E _ (mem_next E J V) L N
  intro j J k K L N U V W S A D
  have R:=(axis_eq (P.same I J V)).mp A
  have T:=(axis_eq (P.same I K W)).mp D
  rw [saved] at R T
  exact B.safe _ E _ (mem_next E J V) _ (mem_next E K W) L N U _ R T

theorem clear_old (H:Feasible p (a+1) (a+1+(d+1)) z)
    (Q:external p a d z x q):
    Spread (members p a d z x) (axis (first p a) (last p a d z) q):=by
  obtain ⟨S,A,rfl⟩:=Q
  intro i I j J N E
  have V:=together I J
  exact excluded H (member.mp I).1 (member.mp J).1 N V.1
    ((axis_eq V).mpr E) ((member.mp I).2.reverse.transfer A) (Int.ModEq.refl _)

theorem arcs_old (H:Feasible p (a+1) (a+1+(d+1)) z) (x:ℕ):
    Arcs (members p a d z x) (first p a) (last p a d z):=by
  intro i I j J k K L M N q E G
  have S:((q.val:ℤ):ZMod p)=q:=by simp
  rw [←S] at E G
  exact H.free _ (member.mp I).1 _ (member.mp J).1 _ (member.mp K).1 L M N
    (((axis_eq (together I J)).mpr E).line ((axis_eq (together I K)).mpr G))

theorem untouched (H:Feasible p (a+1) (a+1+(d+1)) z)
    (C:Spread (members p a d z x) (last p a d z)):
    Board p a d z x (last p a d z):=
  ⟨C,arcs_old H x,fun _ Q=>clear_old H Q,fun _ _ i I=>⟨i,I,rfl⟩⟩

end Digit

end View

end Switch

end Torus.Compression.Repair.Prune
