import TorusFiveArborSumPlace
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

omit [Fact p.Prime] in
theorem move {A₀:ℤ} (P:X-A₀≡U*W+Z [ZMOD (p:ℤ)^k])
    (Q:Y-A₀≡V*W+Z [ZMOD (p:ℤ)^k]):
    X-Y≡(U-V)*W [ZMOD ↑(p^k:ℕ)]:=by
  rw [Int.natCast_pow]
  simpa only [sub_sub_sub_cancel_right,add_sub_add_right_eq_sub,sub_mul] using P.sub Q

omit [Fact p.Prime] in
theorem combine (C:∀i∈E,Coord p a n A B (F i) (F₀ i) (G i))
    (X:i∈E) (Y:j∈E) (Z:l∈E)
    (Q:On p k F₀ G i t₀ c₀) (R:On p k F₀ G j t₀ c₀) (S:On p k F₀ G l t₀ c₀):
    Line (p^(a+k)) (p^n) (F i) (F j) (F l):=by
  have P₁:=(C _ X).project Q
  have P₂:=(C _ Y).project R
  have P₃:=(C _ Z).project S
  refine ⟨F₀ j-F₀ i,F₀ l-F₀ i,B.1-A.1+(p:ℤ)^a*t₀,B.2-A.2,?_,?_,?_,?_⟩
  · exact move P₂ P₁
  · simpa only [Int.natCast_pow,sub_sub_sub_cancel_right,sub_mul] using
      (C _ Y).2.sub (C _ X).2
  · exact move P₃ P₁
  simpa only [Int.natCast_pow,sub_sub_sub_cancel_right,sub_mul] using
    (C _ Z).2.sub (C _ X).2

theorem bound (co:(r*s).Coprime p)
    (H:Cap (r*p^(a+k)) (s*p^n) F) (R:∀i∈E,∀j∈E,∀l∈E,Line r s (F i) (F j) (F l))
    {col:ι→ZMod p} (P:∀i∈E,Place p a n A B (F i) (col i))
    (IE:I⊆E) (JE:J⊆E) (KE:K⊆E) (U:I.Nonempty) (V:J.Nonempty) (W:K.Nonempty)
    (L:∀i∈I,col i=α) (M:∀i∈J,col i=β) (N:∀i∈K,col i=γ)
    (D:α≠β) (T:β≠γ) (J₁:γ≠α):
    I.card+J.card+K.card≤p^k+allowance p k:=by
  have avail (i:ι):∃x y:ℤ,i∈E → Coord p a n A B (F i) x y ∧ (x:ZMod p)=col i:=by
    by_cases Z:i∈E
    · obtain ⟨x,y,Q⟩:=P _ Z
      exact ⟨x,y,fun _=>Q⟩
    exact ⟨0,0,fun Y=>False.elim (Z Y)⟩
  choose x y Q using avail
  have J₂:Clear p k x y E:=by
    intro i X j Y l Z ij il jl t c B₁ B₂ B₃
    apply H _ _ _ ij il jl
    exact (Torus.split ((co.pow_right (a+k)).mul_right (co.pow_right n)) _ _ _).mpr
      ⟨R i X j Y l Z,combine (fun _ T=>(Q _ T).1) X Y Z B₁ B₂ B₃⟩
  exact three ι k J₂ (fun i X=>((Q _ (IE X)).2.trans (L i X)))
    (fun j Y=>(Q _ (JE Y)).2.trans (M j Y)) (fun l Z=>(Q _ (KE Z)).2.trans (N l Z))
    IE JE KE U V W D T J₁

#print axioms bound

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
