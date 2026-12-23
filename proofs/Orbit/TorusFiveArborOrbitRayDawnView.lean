import TorusFiveArborOrbitRayDawnPopular
namespace Torus.Duplex.Ridge.Dawn
open Finset
open scoped Classical Pointwise
noncomputable section
variable {G:Type} [Group G] [Fintype G] {K m n h k d q:ℕ} {S T X Y B:Finset G} {x y z g:G}


def left (T B:Finset G) (y:G):Finset G:=T.filter (fun x=>x/y∈B)
def right (T B:Finset G) (x:G):Finset G:=T.filter (fun y=>x/y∈B)

def bad (T B:Finset G) (K:ℕ):Finset (G×G):=
  (T×ˢT).filter (fun t=>K^6*(right T B t.1 ∩ right T B t.2).card<T.card)

def faults (T B:Finset G) (K:ℕ) (Y:Finset G):Finset (G×G):=
  (Y×ˢY).filter (fun t=>t∈bad T B K)

omit [Fintype G] in
theorem faulty (T B:Finset G) (K:ℕ) (y:G):
    faults T B K (left T B y)=(bad T B K).filter
      (fun p=>y∈right T B p.1 ∩ right T B p.2)
      ∨ y∉T:=by
  by_cases H:y∈T
  · left
    ext ⟨x,z⟩
    constructor
    · intro I
      obtain ⟨L,R⟩:=mem_filter.mp I
      obtain ⟨U,V⟩:=mem_product.mp L
      exact mem_filter.mpr ⟨R,mem_inter.mpr ⟨mem_filter.mpr ⟨H,(mem_filter.mp U).2⟩,
        mem_filter.mpr ⟨H,(mem_filter.mp V).2⟩⟩⟩
    intro I
    obtain ⟨L,R⟩:=mem_filter.mp I
    obtain ⟨U,V⟩:=mem_inter.mp R
    obtain ⟨A,D⟩:=mem_product.mp (mem_filter.mp L).1
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨A,(mem_filter.mp U).2⟩,
      mem_filter.mpr ⟨D,(mem_filter.mp V).2⟩⟩,L⟩
  exact .inr H

omit [Fintype G] in
theorem fault_total (T B:Finset G) (K:ℕ):
    K^6*(∑y∈T,(faults T B K (left T B y)).card)≤T.card^3:=by
  have E:(∑y∈T,(faults T B K (left T B y)).card)=
      ∑p∈bad T B K,(right T B p.1 ∩ right T B p.2).card:=by
    rw [←show ∑p∈bad T B K,(T.filter (fun y=>y∈right T B p.1 ∩ right T B p.2)).card=
      ∑p∈bad T B K,(right T B p.1 ∩ right T B p.2).card from
        sum_congr rfl (fun p _=>by
          rw [filter_mem_eq_inter,inter_eq_right.mpr
            ((inter_subset_left).trans (show right T B p.1⊆T from filter_subset _ _))])]
    trans ∑y∈T,((bad T B K).filter (fun p=>y∈right T B p.1 ∩ right T B p.2)).card
    · exact sum_congr rfl (fun y Y=>congrArg card ((faulty T B K y).resolve_right (not_not.mpr Y)))
    simp only [card_filter]
    exact sum_comm
  rw [E]
  have C:(bad T B K).card≤T.card^2:=by
    simpa only [card_product,sq] using card_le_card (show bad T B K⊆T×ˢT from filter_subset _ _)
  rw [show (3:ℕ)=2+1 by rfl,pow_succ]
  refine le_trans (upper _ _ ?_) (Nat.mul_le_mul_right _ C)
  exact fun p P=>(mem_filter.mp P).2.le

omit [Fintype G] in
theorem degree (T B:Finset G):
    (∑y∈T,(left T B y).card)=∑g∈B,count T g:=by
  rw [total]
  simp only [left,card_filter,sum_product]
  exact sum_comm

end
end Torus.Duplex.Ridge.Dawn
