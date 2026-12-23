import TorusFiveArborMajorityPair
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Pivot
open Torus.Chain Torus.Pencil.Arbor.Depth
variable {W Z:ℤ} {j₀ t:ℕ}

namespace Majority
variable {S T₀:Finset (ZMod (p^k))} {A₁ B₁ C₁:Point} {σ:ι→κ}

def Tie (p:ℕ) (A B C:Point):Prop:=First p A B C ∧ First p A C B

omit [Fact p.Prime] in
theorem tied (p:ℕ) (A B C:Point):Tie p A B C ∨ Tie p B C A ∨ Tie p C A B:=by
  rcases first_or p A B C with U|U
  · rcases first_or p C A B with V|V
    · exact .inl ⟨U,V.reverse⟩
    exact .inr (.inl ⟨V.reverse,U.reverse⟩)
  rcases first_or p B C A with V|V
  · exact .inr (.inr ⟨U.reverse,V.reverse⟩)
  exact .inl ⟨V.reverse,U⟩

def Broad (p a k D:ℕ) [Fact p.Prime] (f:ι→κ→Point) (g:ι→Point):Prop:=
  ∀i j,i≠j → p^k<(slots p a k D (g i) (f i)).card+(slots p a k D (g j) (f j)).card

theorem Broad.pinned (co:(r*s).Coprime p)
    (H:Cap (r*p^(a+k)) (s*p^n) (Function.uncurry f))
    (I:Invariant r s f) (S:Separated p a D (fun i=>f i (σ i)))
    (E:Broad p a k D f (fun i=>f i (σ i)))
    (ij:i≠j) (il:i≠l) (jl:j≠l)
    (Q:Tie p (f i (σ i)) (f j (σ j)) (f l (σ l)))
    (Z:Line r s (f i (σ i)) (f j (σ j)) (f l (σ l)))
    (P:Line (p^a) (p^(a+D)) (f i (σ i)) (f j (σ j)) (f l (σ l))):False:=by
  obtain ⟨v,w,W⟩:=liftPair (S i j ij) Q.1 Q.2 P (f j) (f l) (E j l jl) n
  exact H (i,σ i) (j,v) (l,w) (fun h=>ij (congrArg Prod.fst h))
    (fun h=>il (congrArg Prod.fst h)) (fun h=>jl (congrArg Prod.fst h))
    ((Torus.split ((co.pow_right (a+k)).mul_right (co.pow_right n)) _ _ _).mpr
      ⟨I i j l ij il jl _ _ _ Z _ _ _,W⟩)

theorem Broad.project (co:(r*s).Coprime p)
    (H:Cap (r*p^(a+k)) (s*p^n) (Function.uncurry f))
    (I:Invariant r s f) (S:Separated p a D (fun i=>f i (σ i)))
    (E:Broad p a k D f (fun i=>f i (σ i))):
    Cap (r*p^a) (s*p^(a+D)) (fun i=>f i (σ i)):=by
  intro i j l ij il jl L
  obtain ⟨Z,P⟩:=(Torus.split ((co.pow_right a).mul_right (co.pow_right (a+D))) _ _ _).mp L
  rcases tied p (f i (σ i)) (f j (σ j)) (f l (σ l)) with Q|Q|Q
  · exact E.pinned co H I S ij il jl Q Z P
  · exact E.pinned co H I S jl ij.symm il.symm Q (rotateLine Z) (rotateLine P)
  exact E.pinned co H I S il.symm jl.symm ij Q
    (rotateLine (rotateLine Z)) (rotateLine (rotateLine P))

#print axioms Broad.project

end Majority

end Pivot

end Torus.Compression
