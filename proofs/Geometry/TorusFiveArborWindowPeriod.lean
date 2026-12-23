import TorusFiveArborWindowTest
import TorusFiveArborTiltPeriod
namespace Torus.Branch
open Finset
open scoped Classical
variable {p a b k h r m n:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι:Type} {X Y Z:ι→ℤ} {V:Finset ι} {E:ι→ι→ι→Prop} {i j l:ι}

open Projection
variable {s:ℕ} [Fintype ι]
def edges (r s:ℕ) (g:ι→Point) (i j k:ι):Prop:=
  i≠j ∧ i≠k ∧ j≠k ∧ Line r s (g i) (g j) (g k)

theorem realize (co:(r*s).Coprime p) (ha:0<a) (g:ι→Point):
    Test p a X (edges r s g) b 0 univ (fun _=>0) ↔
    ∃f:ι→Point,Cap (r*p^a) (s*p^b) f ∧
      ∀i,(f i).1 ≡ (g i).1 [ZMOD r] ∧ (f i).2 ≡ (g i).2 [ZMOD s] ∧
        (f i).1 ≡ X i [ZMOD (p^a:ℕ)]:=by
  rw [root ha]
  have C:=(co.pow_right a).mul_right (co.pow_right b)
  constructor
  · rintro ⟨Y,L⟩
    choose f U V W T using (fun i=>glue C (g i) (X i,Y i))
    refine ⟨f,?_,fun i=>⟨U i,V i,W i⟩⟩
    intro i j k ij ik jk R
    obtain ⟨P,Q⟩:=(Torus.split C _ _ _).mp R
    exact L i (mem_univ _) j (mem_univ _) k (mem_univ _)
      ⟨ij,ik,jk,line_congr (U i) (V i) (U j) (V j) (U k) (V k) P⟩
      (line_congr (W i) (T i) (W j) (T j) (W k) (T k) Q)
  rintro ⟨f,G,L⟩
  refine ⟨fun i=>(f i).2,?_⟩
  rintro i _ j _ k _ ⟨ij,ik,jk,P⟩ Q
  apply G i j k ij ik jk
  apply (Torus.split C _ _ _).mpr
  exact ⟨line_congr (A:=g i) (B:=g j) (C:=g k) (L i).1.symm (L i).2.1.symm
    (L j).1.symm (L j).2.1.symm (L k).1.symm (L k).2.1.symm P,
    line_congr (A:=(X i,(f i).2)) (B:=(X j,(f j).2)) (C:=(X k,(f k).2))
      (L i).2.2.symm (Int.ModEq.refl _) (L j).2.2.symm (Int.ModEq.refl _)
        (L k).2.2.symm (Int.ModEq.refl _) Q⟩

abbrev Slots (r s p a:ℕ):=Fin (tau r s)×Fin (p^a)

def Demand (r s p a b:ℕ):Prop:=
  ∃g:Slots r s p a→Point,
    Test p a (fun i=>i.2.val) (edges r s g) b 0 univ (fun _=>0)

theorem demand_iff (hr:0<r) (hs:0<s) (ha:0<a) (co:(r*s).Coprime p):
    Demand r s p a b ↔ Arranged r s p a b (tau r s):=by
  have hp:p.Prime:=Fact.out
  constructor
  · rintro ⟨g,T⟩
    obtain ⟨f,G,_⟩:=(realize co ha g).mp T
    rw [arranged_iff hp hr hs co]
    refine le_antisymm (amplify_bound hp hr hs co a b) ?_
    have h:Fintype.card (Slots r s p a)=p^a*tau r s:=by simp [mul_comm]
    let e:Fin (p^a*tau r s)≃Slots r s p a:=(Fintype.equivFinOfCardEq h).symm
    exact le_tau (Nat.mul_pos hr (Nat.pow_pos hp.pos)) ⟨fun i=>f (e i),
      fun _ _ _ ij ik jk=>G _ _ _ (e.injective.ne ij) (e.injective.ne ik) (e.injective.ne jk)⟩
  rintro ⟨g,G,M,_⟩
  refine ⟨g,(realize co ha g).mpr ⟨g,G,?_⟩⟩
  intro i
  exact ⟨Int.ModEq.refl _,Int.ModEq.refl _,by rw [Nat.cast_pow];exact M _ _⟩

theorem period_tree (hr:0<r) (ha:0<a) (co:r.Coprime p):
    (exactFormula (r*p^a)).factorization p≤b ↔
      ∀s∈(period r).divisors,Demand r s p a b:=by
  have hp:p.Prime:=Fact.out
  have hm:1<r*p^a:=(Nat.one_lt_pow ha.ne' hp.one_lt).trans_le (Nat.le_mul_of_pos_left _ hr)
  rw [period_table hp hr ha co hm]
  exact forall_congr' fun s=>forall_congr' fun h=>(demand_iff hr
    (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp h).1 (period_pos r))
      ha (divisor_coprime hp co h)).symm

#print axioms realize
#print axioms period_tree

end Torus.Branch
