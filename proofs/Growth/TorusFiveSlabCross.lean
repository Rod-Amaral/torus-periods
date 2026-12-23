import TorusFiveSlabTwo
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d m n k p q t j r l:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a b t} {T:Finset (Fin t)} {i j k:Fin t}
variable [Fact q.Prime] {P:ℤ}
open Fair (dig baseEq digitEq advance switch)

theorem Board.crowd (F:Board q a b t) (lt:l<b) (high:3≤T.card)
    (g:∀i∈T,F.Here i x l P) (hi:i∈T): ¬F.Moves i x l:=by
  have H:F.holds x T (q^l):=fun j hj u k hk v=>(g j hj u).trans (g k hk v).symm
  rintro ⟨u,v,E⟩
  exact E ((one_more H high lt i hi u).trans (one_more H high lt i hi v).symm)

theorem Board.crossing (F:Board q a b t) (odd:2<q) (lt:l<b) (xy:x≠y)
    (A:F.Here i x l P) (M:F.Moves i x l) (high:3≤T.card)
    (g:∀j∈T,F.Here j y l P):F.Here i y l P:=by
  classical
  by_contra Z
  obtain ⟨a,ha⟩:=card_pos.mp (by omega:0<T.card)
  have B:=((g a ha).dichotomy odd i).resolve_left Z
  let S:=T.filter (fun j=>F.Away j x l P)
  have low:S.card≤1:=by
    apply card_le_one.mpr
    intro j hj k hk
    by_contra E
    obtain ⟨u,U⟩:=mem_filter.mp hj
    obtain ⟨v,V⟩:=mem_filter.mp hk
    exact F.no_two odd xy E A B M (g j u) U (F.crowd lt high g u)
      (g k v) V (F.crowd lt high g v)
  have size:2≤(T\S).card:=by rw [card_sdiff_of_subset (show S⊆T from filter_subset _ _)];omega
  have ni:i∉T:=fun h=>Z (g _ h)
  have big:3≤(insert i (T\S)).card:=by
    rw [card_insert_of_notMem (fun h=>ni (mem_sdiff.mp h).1)]
    omega
  refine F.crowd (P:=P) (x:=x) lt big ?_ (mem_insert_self _ _) M
  intro j hj
  rcases mem_insert.mp hj with rfl|v
  · exact A
  exact (A.dichotomy odd j).resolve_right (fun L=>(mem_sdiff.mp v).2
    (mem_filter.mpr ⟨(mem_sdiff.mp v).1,L⟩))

#print axioms Board.crossing

end Torus.Duplex.Ridge
