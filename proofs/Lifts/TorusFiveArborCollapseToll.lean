import TorusFiveArborCollapseCost
import TorusFiveArborTallToll
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Crossing
variable {u v w g h:ℤ→ℤ} {α β γ:ℤ} {i j l:ι} {S T:Finset ι} {q e:ℕ}

open Genuine

namespace Collapse

open Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.PrimeBudget
variable {h j₀ k₀:ℕ}

theorem order (H:Near.Apart p a P Q):
    ∃b<a, Torus.Tree.Exact p b (Q.1-P.1) ∧ (p:ℤ)^(b+1)∣Q.2-P.2:=by
  have K:∃j:ℕ,¬(p:ℤ)^j∣Q.1-P.1:=⟨a,H.1⟩
  have W:=Nat.find_min' K H.1
  obtain ⟨j,J⟩:=Nat.exists_eq_succ_of_ne_zero
    (show Nat.find K≠0 by intro R;have:=Nat.find_spec K;rw [R] at this;simp at this)
  have D:(p:ℤ)^j∣Q.1-P.1:=of_not_not (Nat.find_min K (by omega:j<Nat.find K))
  exact ⟨j,by omega,⟨D,by simpa only [J] using Nat.find_spec K⟩,H.2 j (by omega) D⟩

theorem toll (hp:p.Prime) (ha:0<a) {f:Fin k→Point} {V:Finset (Fin k)}
    (H:Cap (p^a) (p^(a+h)) f) (S:Clean p a f V) (J:d<V.card):
    V.card-1+bill p a d≤h*(p^a-p^(a-1))+p^(a-1):=by
  have Q:Tall.Graph p a f V:=by
    intro i I j K N
    obtain ⟨b,B,E,R⟩:=order (S _ I _ K N)
    exact ⟨b,B,E,(pow_dvd_pow _ (Nat.le_succ b)).trans R⟩
  obtain ⟨i,I,B⟩:=weightLong hp Q.follows a (zero_add a) J (by intro i _ j _;simp)
  simp only [pow_zero,one_mul] at B
  apply B.trans
  apply le_trans _ (Torus.PrimeBudget.limit hp ha H (V.erase i) (notMem_erase i V))
  apply sum_le_sum
  intro j K
  obtain ⟨N,U⟩:=mem_erase.mp K
  obtain ⟨b,L,T,R⟩:=order (S _ I _ U N.symm)
  change long p a ((f i).2,(f i).1) ((f j).2,(f j).1)≤_
  have X:=(pow_dvd_pow _ (Nat.le_succ b)).trans R
  rw [Torus.PrimeBudget.lower (A:=((f i).2,(f i).1)) (B:=((f j).2,(f j).1)) hp L X T.1 T.2]
  exact Torus.PrimeBudget.charge hp L ⟨T.1,T.2,R⟩

theorem larger_sheet (S:Near.Split p a f V):∃W⊆V,V.card≤2*W.card ∧ Clean p a f W:=by
  obtain ⟨b,B⟩:=S
  have A:=card_filter_add_card_filter_not (s:=V) (fun i=>b i=true)
  by_cases K:V.card≤2*(V.filter (fun i=>b i=true)).card
  · refine ⟨_,filter_subset _ _,K,?_⟩
    intro i I j J N
    exact B _ (mem_filter.mp I).1 _ (mem_filter.mp J).1 N
      ((mem_filter.mp I).2.trans (mem_filter.mp J).2.symm)
  refine ⟨V.filter (fun i=>¬b i=true),filter_subset _ _,by omega,?_⟩
  intro i I j J N
  exact B _ (mem_filter.mp I).1 _ (mem_filter.mp J).1 N
    ((Bool.not_eq_true _ |>.mp (mem_filter.mp I).2).trans
      (Bool.not_eq_true _ |>.mp (mem_filter.mp J).2).symm)

end Collapse


end Crossing

end Torus.Projection.Energy.Fill
