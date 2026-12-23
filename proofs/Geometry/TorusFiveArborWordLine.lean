import TorusFiveArborWordArithmetic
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

theorem rounded (co:(r*s).Coprime p)
    (H:Cap (r*p^(a+k)) (s*p^n) F) (R:∀i∈E,∀j∈E,∀l∈E,Line r s (F i) (F j) (F l))
    {col:ι→ZMod p} (P:∀i∈E,Place p a n A B (F i) (col i))
    (IE:I⊆E) (JE:J⊆E) (KE:K⊆E) (U:I.Nonempty) (V:J.Nonempty) (W:K.Nonempty)
    (L:∀i∈I,col i=α) (M:∀i∈J,col i=β) (N:∀i∈K,col i=γ)
    (D:α≠β) (T:β≠γ) (J₁:γ≠α):
    Rounded p k I.card J.card K.card:=by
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
  apply (fit_iff (card_pos.mpr U) (card_pos.mpr V) (card_pos.mpr W)).mp
  exact fit ι k J₂ (fun i X=>((Q _ (IE X)).2.trans (L i X)))
    (fun j Y=>(Q _ (JE Y)).2.trans (M j Y)) (fun l Z=>(Q _ (KE Z)).2.trans (N l Z))
    IE JE KE U V W D T J₁

variable [Fintype κ]

theorem rounded_line (co:(r*s).Coprime p)
    (H:Cap (r*p^(a+k)) (s*p^n) (Function.uncurry f))
    (I₀:Constant r s f) (G₀:Gap p a d (f i u) (f j v))
    (ij:i≠j) (il:i≠l) (jl:j≠l)
    (Z:Line r s (f i u) (f j v) (f l w))
    (P:Partner p a d (f i u) (f j v) (f l w))
    (L:First p (f j v) (f l w) (f i u)):
    Rounded p k (copies p a d (f i u) (f i)).card (copies p a d (f j v) (f j)).card
      (copies p a d (f l w) (f l)).card:=by
  obtain ⟨W,N,Q₁,Q₂⟩:=matchAt G₀ P.1.1 P.1.2 P.2 le_rfl
  let I:=piece p a d f i u
  let J:=piece p a d f j v
  let K:=piece p a d f l w
  let E:=I∪(J∪K)
  let col:ι×κ→ZMod p:=fun x=>if x.1=i then 0 else if x.1=j then 1 else W
  have X₀ (x:ι×κ) (T:x∈I):col x=0:=by simp [col,(part T).1]
  have X₁ (x:ι×κ) (T:x∈J):col x=1:=by simp [col,(part T).1,ij.symm]
  have X₂ (x:ι×κ) (T:x∈K):col x=W:=by simp [col,(part T).1,il.symm,jl.symm]
  have R:∀x∈E,∀y∈E,∀z∈E,Line r s (f x.1 x.2) (f y.1 y.2) (f z.1 z.2):=by
    obtain ⟨m,t,X,Y,U,V,D,F⟩:=Z
    have T (x:ι×κ) (B:x∈E):Traces r s (f i u) (f x.1 x.2) X Y:=by
      rcases mem_union.mp B with A|A
      · exact trace A I₀ ⟨0,by simp,by simp⟩
      rcases mem_union.mp A with A|A
      · exact trace A I₀ ⟨m,U,V⟩
      exact trace A I₀ ⟨t,D,F⟩
    exact fun _ x _ y _ z=>(T _ x).line (T _ y) (T _ z)
  have M (x:ι×κ) (T:x∈E):Place p a n (f i u) (f j v) (f x.1 x.2) (col x):=by
    rcases mem_union.mp T with T|T
    · rw [X₀ x T,←Int.cast_zero (R:=ZMod p)]
      exact place G₀ (by simp) (by simp) (part T).2 n
    rcases mem_union.mp T with T|T
    · rw [X₁ x T,←Int.cast_one (R:=ZMod p)]
      exact place G₀ (by simp) (by simp) (part T).2 n
    rw [X₂ x T]
    exact place G₀ Q₁ Q₂ (part T).2 n
  rw [←part_size,←part_size,←part_size]
  have A: (W:ZMod p)≠0:=mt (ZMod.intCast_zmod_eq_zero_iff_dvd W p).mp N
  exact rounded co H R M subset_union_left (subset_union_left.trans subset_union_right)
    (subset_union_right.trans subset_union_right) part_nonempty part_nonempty part_nonempty
    X₀ X₁ X₂ zero_ne_one (distinct G₀ L Q₂) A

#print axioms rounded_line

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
