import TorusFiveArborOffsetLine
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

namespace Rays
variable {F:ι→Point} {M:Finset ι} {θ:ZMod (p^k)}

namespace Fan
open Torus.Compression.Sums
variable {F₀ G:ι→ℤ} {I J K E:Finset ι} {α β γ δ μ ν ξ:ZMod p} {c₀ t₀:ℤ}

namespace Offset
variable {F₁ F₂ F₃:ι→ZMod p} {N e b₀:ℕ} {u₀ v₀ w₀ l₀:ℤ}

omit [Fact p.Prime] in
theorem orders (X:Gap p a D A B) (Y:Gap p a D B C) (Q:Tie p A B C):
    ∃e h,Exact p e (B.2-A.2) ∧ Exact p (e+h) (C.2-B.2):=by
  obtain ⟨_,_,_,M⟩:=X
  obtain ⟨_,_,_,N⟩:=Y
  obtain ⟨e,_,F⟩:=order_below M
  obtain ⟨t,_,G⟩:=order_below N
  have K:e≤t:=le_of_not_gt fun V=>G.2 ((pow_dvd_pow _ V).trans (Q.1.reverse _ (by
    rw [←neg_sub];exact dvd_neg.mpr F.1)))
  exact ⟨e,t-e,F,by rwa [Nat.add_sub_of_le K]⟩

variable [Fintype κ]

structure Counts (r s p a k D:ℕ) [Fact p.Prime] (f:ι→κ→Point) (g:ι→Point):Prop where
  sep:Separated p a D g
  check:∀i j l,i≠j → i≠l → j≠l → Line r s (g i) (g j) (g l) →
    Tie p (g i) (g j) (g l) →
    ∀e h,Exact p e ((g j).2-(g i).2) → Exact p (e+h) ((g l).2-(g j).2) →
    ∃d≤D,Gap p a d (g j) (g l) ∧ ¬Rounded p k
      (Sums.units p h (copies p a d (g i) (f i)).card) (copies p a d (g j) (f j)).card
        (copies p a d (g l) (f l)).card

theorem Counts.pin (co:(r*s).Coprime p)
    (H:Cap (r*p^(a+k)) (s*p^n) (Function.uncurry f))
    (I:Constant r s f) (J:Counts r s p a k D f (fun i=>f i (σ i)))
    (ij:i≠j) (il:i≠l) (jl:j≠l)
    (Q:Tie p (f i (σ i)) (f j (σ j)) (f l (σ l)))
    (Z:Line r s (f i (σ i)) (f j (σ j)) (f l (σ l)))
    (P:Line (p^a) (p^(a+D)) (f i (σ i)) (f j (σ j)) (f l (σ l))):False:=by
  obtain ⟨e,h,X,Y⟩:=orders (J.sep _ _ ij) (J.sep _ _ jl) Q
  obtain ⟨d,U,G,K⟩:=J.check _ _ _ ij il jl Z Q e h X Y
  exact K (unequal co H I (earlier (J.sep _ _ ij) Q.1 P G U) ij il jl Z
    ⟨Q,lowerLine P U⟩ G X Y)

theorem Counts.project (co:(r*s).Coprime p)
    (H:Cap (r*p^(a+k)) (s*p^n) (Function.uncurry f))
    (I:Constant r s f) (J:Counts r s p a k D f (fun i=>f i (σ i))):
    Cap (r*p^a) (s*p^(a+D)) (fun i=>f i (σ i)):=by
  intro i j l ij il jl L
  obtain ⟨Z,P⟩:=(Torus.split ((co.pow_right a).mul_right (co.pow_right (a+D))) _ _ _).mp L
  rcases tied p (f i (σ i)) (f j (σ j)) (f l (σ l)) with Q|Q|Q
  · exact J.pin co H I ij il jl Q Z P
  · exact J.pin co H I jl ij.symm il.symm Q (rotateLine Z) (rotateLine P)
  exact J.pin co H I il.symm jl.symm ij Q
    (rotateLine (rotateLine Z)) (rotateLine (rotateLine P))




#print axioms Counts.project

end Offset

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
