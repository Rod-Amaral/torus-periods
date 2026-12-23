import TorusFiveArborFlowPeriod
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime]
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι}
variable {c:ι→ℕ}  {z:ℕ→ℤ}

namespace Repair
open Torus.Chain Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority Torus.Compression.Pivot.Majority.Rays
variable {W Z M Q:ℤ} {A₀ B₀ C₀:Point} {e t:ℕ} {σ:ι→κ}

namespace Surplus
variable {x y u v w:ι→ZMod p} {t₀ u₀:ZMod p} {S T U E:Event ι p} {F G B C:Finset (Event ι p)}

def Private (B:Finset (Event ι p)) (S:Event ι p) (v:ι→ZMod p):Prop:=
  Affects S v ∧ ∀T∈B,T≠S → ¬Affects T v

def Free (B:Finset (Event ι p)):Prop:=∀S∈B,∃v,Private B S v

def Crosses (S:Event ι p):Prop:=
  ∀v,Affects S v → ∀x,∃t,move x v t∈S

theorem stays (A:¬Affects S v) (H:x∈S) (t:ZMod p):move x v t∈S:=
  Classical.byContradiction fun V=>A ⟨_,H,_,V⟩

theorem zero_move (x v:ι→ZMod p):move x v 0=x:=by funext i;simp [move]

theorem exchange (x u v:ι→ZMod p) (s t:ZMod p):
    move (move x u s) v t=move (move x v t) u s:=by
  funext i
  simp only [move]
  ring

theorem crosses (L:S=Set.univ ∨ Equation S):Crosses S:=by
  obtain ⟨f,K,R⟩:=Flow.row L
  intro v A x
  have P:f v-f 0≠0:=by
    obtain ⟨y,Y,t,G⟩:=A
    intro N
    apply G
    rw [R,K,N,(R _).mp Y]
    ring
  exact ⟨-f x/(f v-f 0),by rw [R,K,div_mul_cancel₀ _ P];ring⟩

theorem proper (L:Equation S):∃v,Affects S v:=by
  obtain ⟨i,j,k,m,c,A,B,rfl⟩:=L
  let y:ι→ZMod p:=fun l=>if l=k then c else 0
  let v:ι→ZMod p:=fun l=>if l=k then 1 else 0
  exact ⟨v,y,by simp [y,A,B],1,by simp [move,y,v,A,B]⟩

theorem Free.sub (H:Free B) (U:C⊆B):Free C:=by
  intro S Q
  obtain ⟨v,A,D⟩:=H S (U Q)
  exact ⟨v,A,fun T K=>D T (U K)⟩

end Surplus

end Repair

end Torus.Compression
