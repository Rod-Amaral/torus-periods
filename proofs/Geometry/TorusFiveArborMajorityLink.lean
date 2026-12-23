import TorusFiveArborMajorityLevel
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

/-- Each pair may use its own level and its own way to lift a line. -/
def Link (p a k D:ℕ) [Fact p.Prime] (f:ι→κ→Point) (g:ι→Point) (i j:ι):Prop:=
  ∃d≤D,Gap p a d (g i) (g j) ∧
    (Group p a (a+k) d (f i) ∨ Group p a (a+k) d (f j) ∨
      p^k<(slots p a k d (g i) (f i)).card+(slots p a k d (g j) (f j)).card)

theorem Link.reverse (L:Link p a k D f g i j):Link p a k D f g j i:=by
  obtain ⟨d,U,G,K⟩:=L
  refine ⟨d,U,G.symm,?_⟩
  rw [add_comm (slots p a k d (g j) (f j)).card]
  tauto

theorem Link.lift (co:(r*s).Coprime p)
    (H:Cap (r*p^(a+k)) (s*p^n) (Function.uncurry f))
    (I:Invariant r s f) (S:Separated p a D (fun i=>f i (σ i)))
    (E:Link p a k D f (fun i=>f i (σ i)) j l)
    (ij:i≠j) (il:i≠l) (jl:j≠l)
    (Q:Tie p (f i (σ i)) (f j (σ j)) (f l (σ l)))
    (Z:Line r s (f i (σ i)) (f j (σ j)) (f l (σ l)))
    (P:Line (p^a) (p^(a+D)) (f i (σ i)) (f j (σ j)) (f l (σ l))):False:=by
  have K (v w:κ) (W:Line (p^(a+k)) (p^n) (f i (σ i)) (f j v) (f l w)):False:=
    H (i,σ i) (j,v) (l,w) (fun h=>ij (congrArg Prod.fst h))
      (fun h=>il (congrArg Prod.fst h)) (fun h=>jl (congrArg Prod.fst h))
      ((Torus.split ((co.pow_right (a+k)).mul_right (co.pow_right n)) _ _ _).mpr
        ⟨I i j l ij il jl _ _ _ Z _ _ _,W⟩)
  obtain ⟨d,V,G,L|L|L⟩:=E
  · obtain ⟨v,W⟩:=one L (Nat.le_add_right a k) V (S _ _ il.symm) Q.2.reverse
      (.inr (.inl G.symm)) (rotateLine (rotateLine P)) n
    exact K _ _ (rotateLine W)
  · obtain ⟨w,W⟩:=one L (Nat.le_add_right a k) V (S _ _ ij) Q.1
      (.inr (.inr G)) P n
    exact K _ _ W
  obtain ⟨v,w,W⟩:=liftPair (earlier (S _ _ ij) Q.1 P G V) Q.1 Q.2 (lowerLine P V)
    (f j) (f l) L n
  exact K _ _ W

#print axioms Link.lift

end Majority

end Pivot

end Torus.Compression
