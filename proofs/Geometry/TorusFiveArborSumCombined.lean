import TorusFiveArborSumPieces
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

theorem distinct (G:Gap p a d A B) (E:First p B C A)
    (Q:C.2-A.2≡W*(B.2-A.2) [ZMOD (p:ℤ)^(a+d)]): (1:ZMod p)≠W:=by
  intro V
  have P:(p:ℤ)∣W-1:=by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [←V,sub_self]
  obtain ⟨j,J,_,N⟩:=G
  obtain ⟨h,H,L⟩:=order_below N
  have B₁:C.2-B.2≡(W-1)*(B.2-A.2) [ZMOD (p:ℤ)^(a+d)]:=by
    simpa only [sub_mul,one_mul,sub_sub_sub_cancel_right] using Q.sub_right (B.2-A.2)
  have K:(p:ℤ)^(h+1)∣C.2-B.2:=by
    apply (B₁.of_dvd (pow_dvd_pow _ (show h+1≤a+d by omega))).dvd_iff.mpr
    rw [pow_succ']
    exact mul_dvd_mul P L.1
  apply L.2
  rw [←neg_sub]
  exact dvd_neg.mpr (E _ K)

variable [Fintype κ]

theorem combined (co:(r*s).Coprime p)
    (H:Cap (r*p^(a+k)) (s*p^n) (Function.uncurry f))
    (I₀:Constant r s f) (G₀:Gap p a d (f i u) (f j v))
    (ij:i≠j) (il:i≠l) (jl:j≠l)
    (Z:Line r s (f i u) (f j v) (f l w))
    (P:Partner p a d (f i u) (f j v) (f l w))
    (L:First p (f j v) (f l w) (f i u)):
    (copies p a d (f i u) (f i)).card+(copies p a d (f j v) (f j)).card+
      (copies p a d (f l w) (f l)).card≤p^k+allowance p k:=by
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
  exact bound co H R M subset_union_left (subset_union_left.trans subset_union_right)
    (subset_union_right.trans subset_union_right) part_nonempty part_nonempty part_nonempty
    X₀ X₁ X₂ zero_ne_one (distinct G₀ L Q₂) A

#print axioms combined

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
