import TorusFiveArborOrbitRaySkyExact
namespace Torus.Duplex.Forest
open Finset
open scoped Classical
noncomputable section
variable {α β ι:Type} {n m k h d r a b:ℕ}

variable [Fintype α] {P Q:α → Prop}

def event (P:α → Prop):Finset α:=univ.filter P

def chance (P:α → Prop):ℚ:=(event P).card/(Fintype.card α:ℚ)

theorem member {x:α}:x∈event P ↔ P x:=by simp [event]

theorem chance_nonneg (P:α → Prop):0≤chance P:=by unfold chance;positivity

theorem chance_mono (I:∀x,P x → Q x):chance P≤chance Q:=by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_le_card (show event P⊆event Q from fun x X=>member.mpr (I x (member.mp X)))

theorem chance_iff (I:∀x,P x ↔ Q x):chance P=chance Q:=
  congrArg chance (funext fun x=>propext (I x))

theorem chance_false (α:Type) [Fintype α]:chance (fun _:α=>False)=0:=by
  simp [chance,event]

theorem chance_add (I:∀x,P x → ¬Q x):chance (fun x=>P x ∨ Q x)=chance P+chance Q:=by
  have E:event (fun x=>P x ∨ Q x)=event P ∪ event Q:=by ext x;simp [member]
  have D:Disjoint (event P) (event Q):=
    disjoint_left.mpr fun x X Y=>I x (member.mp X) (member.mp Y)
  rw [chance,E,card_union_of_disjoint D,Nat.cast_add,add_div]
  rfl

theorem chance_sum (S:Finset ι) (V:ι → α → Prop):
    chance (fun x=>∃i∈S,V i x)≤∑i∈S,chance (V i):=by
  have E:event (fun x=>∃i∈S,V i x)=S.biUnion (fun i=>event (V i)):=by
    ext x
    simp [member,mem_biUnion]
  unfold chance
  rw [E,←sum_div,←Nat.cast_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_biUnion_le

variable [Nonempty α]

theorem chance_true (α:Type) [Fintype α] [Nonempty α]:chance (fun _:α=>True)=1:=by
  have L:0<Fintype.card α:=Fintype.card_pos
  simp [chance,event,ne_of_gt L]

theorem chance_not (P:α → Prop):chance (fun x=>¬P x)=1-chance P:=by
  have L:=chance_add (P:=P) (Q:=fun x=>¬P x) (fun _ X Y=>Y X)
  rw [chance_iff (Q:=fun _:α=>True) (fun _=>iff_true_intro (Classical.em _)),chance_true] at L
  linarith

theorem chance_le_one (P:α → Prop):chance P≤1:=
  (chance_mono (fun _ _=>True.intro)).trans_eq (chance_true α)

theorem chance_avoid (H:chance P<1):∃x,¬P x:=by
  by_contra! L
  exact H.not_ge ((chance_true α).symm.le.trans (chance_mono (fun x _=>L x)))

end
end Torus.Duplex.Forest
