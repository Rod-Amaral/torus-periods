import TorusFiveArborOffsetShift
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

variable [Fintype κ]

theorem unequal (co:(r*s).Coprime p)
    (H:Cap (r*p^(a+k)) (s*p^n) (Function.uncurry f))
    (I₀:Constant r s f) (G₀:Gap p a d (f i u) (f j v))
    (ij:i≠j) (il:i≠l) (jl:j≠l)
    (Z:Line r s (f i u) (f j v) (f l w))
    (P:Partner p a d (f i u) (f j v) (f l w))
    (G₁:Gap p a d (f j v) (f l w))
    (X:Exact p e ((f j v).2-(f i u).2)) (Y:Exact p (e+h) ((f l w).2-(f j v).2)):
    Rounded p k (units p h (copies p a d (f i u) (f i)).card) (copies p a d (f j v) (f j)).card
      (copies p a d (f l w) (f l)).card:=by
  by_cases D₀:h=0
  · subst h
    rw [add_zero] at Y
    have L:First p (f j v) (f l w) (f i u):=by
      intro b T
      have B:b≤e:=le_of_not_gt (fun M=>Y.2 ((pow_dvd_pow _ M).trans T))
      rw [←neg_sub]
      exact dvd_neg.mpr ((pow_dvd_pow _ B).trans X.1)
    simpa [Sums.units] using rounded_line co H I₀ G₀ ij il jl Z P L
  have B:e+h<a+d:=by
    obtain ⟨j,J,_,T⟩:=G₁
    exact lt_of_not_ge (fun U=>T ((pow_dvd_pow _ (by omega:j+d+1≤e+h)).trans Y.1))
  obtain ⟨W,_,Q₁,Q₂⟩:=matchAt G₀ P.1.1 P.1.2 P.2 le_rfl
  let I:=piece p a d f i u
  let J:=piece p a d f j v
  let K:=piece p a d f l w
  let E:=I∪(J∪K)
  let col:ι×κ→ℤ:=fun x=>if x.1=i then 0 else if x.1=j then 1 else W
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
  have M (x:ι×κ) (T:x∈E):Site p a h n (f i u) (f j v) (f x.1 x.2) (col x):=by
    rcases mem_union.mp T with T|T
    · rw [X₀ x T]
      exact site G₀ X B (by simp) (by simp) (part T).2 n
    rcases mem_union.mp T with T|T
    · rw [X₁ x T]
      exact site G₀ X B (by simp) (by simp) (part T).2 n
    rw [X₂ x T]
    exact site G₀ X B Q₁ Q₂ (part T).2 n
  rw [←part_size,←part_size,←part_size]
  exact precision co H R (Nat.pos_of_ne_zero D₀) (offset X B Y Q₂) M subset_union_left (subset_union_left.trans subset_union_right)
    (subset_union_right.trans subset_union_right) part_nonempty part_nonempty part_nonempty
    X₀ X₁ X₂

#print axioms unequal

end Offset

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
