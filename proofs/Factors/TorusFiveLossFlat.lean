import TorusFiveLossStrong
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d b k x y:ℕ} {r i:ZMod p} {S:Finset (ℕ × ZMod p)}


theorem Feasible.last_flat (h:Feasible p 2 (n+1) z) (flat:¬Active (root p z))
    (live:¬Quiet p 2 z) (q:Quiet p 1 (child z i)) (j:F) :
    ∃ r:F, Loss p 1 1 z (put i j.val) r ∧ load 2 1 r z (put i j.val)≠0 := by
  let f (i:F) := root p (child z i)
  have same (u:F) : f i u=f i j := by
    have hu : u.val<p^1 := by rw [pow_one];exact ZMod.val_lt u
    have hj : j.val<p^1 := by rw [pow_one];exact ZMod.val_lt j
    unfold f root
    rw [ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd]
    simpa using Quiet.deep (Lip.sub h.lip i) q hu hj (k:=0) (by simp)
  have eq : multRow (f i) j=p := by
    rw [multRow,filter_true_of_mem (fun u _ => same u),card_univ,ZMod.card]
  have someAct : ∃ l:F, Active (f l) := by
    by_contra! no
    apply live
    exact all_quiet h.lip flat (fun l => all_quiet (Lip.sub h.lip l) (no l)
      (fun _ => zero_quiet p _))
  obtain ⟨l,u,v,ne⟩ := someAct
  have li : l≠i := by rintro rfl;exact ne ((same u).trans (same v).symm)
  obtain ⟨t,nt⟩ : ∃ t, f l t≠f i j := by
    by_cases e:f l u=f i j
    · exact ⟨v,fun g => ne (e.trans g.symm)⟩
    exact ⟨u,e⟩
  apply h.unequal flat li nt
  change multRow (f l) t<multRow (f i) j
  rw [eq,multRow]
  conv_rhs => rw [←ZMod.card p,←card_univ]
  apply card_lt_card
  refine ⟨filter_subset _ _,fun h => ne ?_⟩
  exact ((mem_filter.mp (h (mem_univ u))).2).trans (mem_filter.mp (h (mem_univ v))).2.symm

theorem Feasible.first_shield (odd:2<p) (h:Feasible p (a+1) (a+1+(b+1)) z) :
    ∃ x<p^(a+1),∃ d≤b,∃ r,Shield p a d z x r := by
  obtain ⟨k,w⟩ := h.walk odd
  obtain ⟨x,hx,S,c,f⟩ := w.empty odd h
  obtain ⟨⟨d,r⟩,hd⟩ := card_pos.mp (c.symm ▸ w.positive : 0<S.card)
  exact ⟨x,hx,d,(f _ hd).1,r,(f _ hd).2⟩

theorem Feasible.exit_two (odd:2<p) (h:Feasible p 2 (2+(b+1)) z)
    (live:¬Quiet p 2 z) (flat:¬Active (root p z)) (q:Quiet p 1 (child z i)) :
    Deficit p 1 b p z := by
  have hb := h.level_one odd
  rw [show 2+(b+1)=1+(b+1)+1 by omega] at h
  obtain ⟨x,hx,d,le,r,g⟩ := (h.restrict i).first_shield odd
  have ax : (x:F).val=x := ZMod.val_natCast_of_lt (by simpa using hx)
  obtain ⟨s,w,nz⟩ := h.last_flat flat live q (x:F)
  rw [ax] at w nz
  let J (s:F) := ((0:ℕ),s)
  have inj : Function.Injective J := fun _ _ e => congrArg Prod.snd e
  have outside : (d,r)∉(units p).image J := by
    intro hm
    obtain ⟨t,_,e⟩ := mem_image.mp hm
    exact (g.pos q).ne (congrArg Prod.fst e)
  refine ⟨_,put_lt i hx,insert (d,r) ((units p).image J),?_,?_,1,hb,s,?_,w⟩
  · rw [card_insert_of_notMem outside,card_image_of_injective _ inj,units_card]
    omega
  · intro u hu
    rcases mem_insert.mp hu with rfl|e
    · exact ⟨le,g.branch h⟩
    obtain ⟨t,ht,rfl⟩ := mem_image.mp e
    exact ⟨Nat.zero_le _,h.exit_holes live flat q _ ht _ hx⟩
  intro u
  rcases mem_insert.mp u with e|e
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact nz (g.branch h).2.1
  obtain ⟨t,_,e⟩ := mem_image.mp e
  exact Nat.zero_ne_one (congrArg Prod.fst e)

#print axioms Feasible.exit_two
end Torus.Pencil
