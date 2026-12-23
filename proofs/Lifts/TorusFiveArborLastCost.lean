import TorusFiveArborLastMissing
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

open Torus.Compression.Pivot.Majority.Rays.Fan

variable {r:ZMod p}

open Torus.Compression.Pivot.Majority.Rays.Fan.Tall
variable {h e : ℕ}

namespace Last
variable {c u v w : ℕ}

variable {α β γ ξ η : ZMod p}

theorem Full.deep (A:Full p m d z r x y) (D:t≤d) (Y:y<p^(m+1)):
    DeepPair p m t z x:=by
  refine ⟨y,Y,A.1,?_⟩
  have E:=Int.modEq_iff_dvd.mp A.2
  have U:(p:ℤ)^(m+d)∣p^d*r.val*((y:ℤ)-x):=by
    obtain ⟨v,V⟩:=A.1.1
    exact ⟨r.val*v,by rw [V,pow_add];ring⟩
  have Q:=dvd_sub U ((pow_dvd_pow _ (by omega:m+d≤m+1+d)).trans E)
  rw [sub_sub_cancel] at Q
  exact (pow_dvd_pow _ (by omega:m+t≤m+d)).trans Q

theorem force (H:Feasible p (m+1) n z) (O:2<p) (K:Together p m z (range (p^(m+1))))
    (X:x<p^m) (B:¬Blocked m (paint p m z) x):
    ∃α:ZMod p,DeepPair p m m z (slot p m x α):=by
  obtain ⟨α,β,N,T⟩:=repeats H O X
  have E:=slot_exact (m:=m) (x:=x) N
  have A:DeepPair p m 1 z (slot p m x α):=
    ⟨slot p m x β,slot_lt X _,E,equal_tint (H.lip E.1) T⟩
  obtain ⟨i,I,r,R,y,Y,F⟩:=A.place m
  by_cases W:m≤ i+1
  · exact ⟨α,F.deep W Y⟩
  exact (B ⟨m-(i+1),by omega,missing H K X Y F (R.resolve_right (by omega))
    (by omega) (by omega)⟩).elim

omit [Fact p.Prime] in
theorem slot_same (X:x<p^m) (Y:y<p^m) (D:Same p m (slot p m x α) (slot p m y β)):x=y:=by
  have E:(p:ℤ)^m∣(y:ℤ)-x:=by
    obtain ⟨u,Q⟩:=D
    simp only [slot,Nat.cast_add,Nat.cast_mul,Nat.cast_pow] at Q
    exact ⟨u-β.val+α.val,by linear_combination Q⟩
  rw [←Int.natCast_pow,←Int.modEq_iff_dvd,Int.natCast_modEq_iff] at E
  exact E.eq_of_lt_of_lt X Y

theorem cost (O:2<p) (H:Feasible p (m+1) (m+1+(c+m)+1) z)
    (K:Together p m z (range (p^(m+1)))) (L:S⊆range (p^m))
    (A:∀x∈S,¬Blocked m (paint p m z) x) (Q:p^m≤b*S.card):
    p+(m+1)*(p-1)<4*b*p^(c+3):=by
  have W (x:ℕ) (X:x∈S):=force H O K (mem_range.mp (L X)) (A x X)
  choose! f F using W
  let g:=fun x=>slot p m x (f x)
  have V:S.image g⊆range (p^(m+1)):=by
    intro i I
    obtain ⟨u,U,rfl⟩:=mem_image.mp I
    exact mem_range.mpr (slot_lt (mem_range.mp (L U)) _)
  have B:Rows p m (S.image g):=by
    intro i I j J D
    obtain ⟨u,U,rfl⟩:=mem_image.mp I
    obtain ⟨v,E,rfl⟩:=mem_image.mp J
    exact congrArg g (slot_same (mem_range.mp (L U)) (mem_range.mp (L E)) D)
  refine limit O H V B (K.sub V) ?_ ?_
  · simpa only [forall_mem_image] using F
  have T:Set.InjOn g ↑S:=by
    intro i I j J E
    apply slot_same (α:=f i) (β:=f j) (mem_range.mp (L I)) (mem_range.mp (L J))
    change (p:ℤ)^m∣(g j:ℤ)-g i
    simp [E]
  rwa [card_image_of_injOn T]

end Last

end Torus.Chain.Canopy
