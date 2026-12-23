import TorusFiveArborViewTask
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

theorem board (C:Jobs p a d z w) (x:ℕ):Board p a d z x (last p a d w):=by
  obtain ⟨P,T,B,V,L⟩:=jobs_iff.mp C
  constructor
  · intro i I j J N E
    have X:=(member.mp I).1
    have Y:=(member.mp J).1
    have G:=together I J
    exact B _ X _ Y N G ((top (P.same X Y G).2).mpr E)
  · intro i I j J k K L₁ L₂ L₃ q A D
    have S:((q.val:ℤ):ZMod p)=q:=by simp
    rw [←S] at A D
    have X:=(member.mp I).1
    have Y:=(member.mp J).1
    have Z:=(member.mp K).1
    have G:=P.same X Y (together I J)
    have R:=P.same X Z (together I K)
    exact L _ X _ Y _ Z L₁ L₂ L₃ G.1 R.1 _ ((axis_eq G).mpr A) ((axis_eq R).mpr D)
  · rintro q ⟨S,A,rfl⟩ i I j J N E
    have X:=(member.mp I).1
    have Y:=(member.mp J).1
    have G:=P.same X Y (together I J)
    exact V _ X _ Y N G.1 _ ((axis_eq G).mpr E) ((member.mp I).2.reverse.transfer A)
  intro q Q i I
  obtain ⟨S,A,rfl⟩:=(mem_filter.mp Q).2
  obtain ⟨X,M⟩:=member.mp I
  obtain ⟨j,J⟩:=T _ X S (active M.reverse A)
  exact ⟨j,mem_next I J.1 J.2.1,(echo_eq P X J.1 J.2.1).mp J⟩

theorem ready_iff:Ready p a d z ↔ ∀x<p^(a+1),∃F,Board p a d z x F:=by
  constructor
  · exact fun C x _=>⟨_,board C.jobs x⟩
  intro K x X
  obtain ⟨F,L⟩:=K x X
  exact ⟨_,L.task⟩

theorem independent (D:0<d) (H:Feasible p (a+1) (a+1+(d+1)) z):
    (∃w,Low p a d z w ∧ Trace p a d z w ∧ Feasible p (a+1) (a+1+(d+1)) w ∧
      Short p (a+1) (d+1) w) ↔ Apart p a d z ∧ ∀x<p^(a+1),∃F,Board p a d z x F:=by
  rw [decompose D H,ready_iff]

end Digit

end View

end Switch

end Torus.Compression.Repair.Prune
