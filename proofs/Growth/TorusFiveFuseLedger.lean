import TorusFiveFuseCover
namespace Torus.Pencil.Fuse
open Finset

def along (e f:Map) (i j r:K) : Finset K :=
  univ.filter (fun k=> k≠j ∧ e i k=e i j ∧ f i k=f i j+r*(k-j))

def spent (a b:K) := if a=b then (27:ℕ) else 0
structure Ledger (e f g:Map) (pre:K→ℕ) (R:ℕ) : Prop where
  third:∀i j t,t≠0→ pre t+6*side e t i (e i j)+18*#(along e f i j t)+spent (g i j) t ≤27
  fourth:∀i j,R+6*cross e i (e i j)+18*(same e f i (e i j) (f i j)-1)+spent (g i j) 0≤81
  holes:∀i j,g i j=0→∃s,skips e f i j s

variable {e f:Map} {i j k u v w r:K} {d R:ℕ}
variable {g:Map} {pre:K→ℕ} (L:Ledger e f g pre R)

theorem signs : ∀r t:K, r≠0→ t≠0→t=r ∨ t= -r:=by decide +kernel

include L

theorem locked (i j:K)
    (all:∀t,t≠0→0<pre t+6*side e t i (e i j)) : g i j=0:=by
  by_contra n
  have H:=L.third i j _ n
  have:=all _ n
  unfold spent at H
  rw [ite_eq_left rfl] at H;omega

theorem ban (t:K) (nz:t≠0) (h:9<pre t) (i j:K) : #(along e f i j t)=0:=by
  have:=L.third i j t nz
  omega

theorem count (nz:r≠0) (hot:9<pre (-r)) (i j:K):
    size e i (e i j)≤same e f i (e i j) (f i j)+#(along e f i j r):=by
  have H:=ban L (-r) (neg_ne_zero.mpr nz) hot i j
  unfold size same
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro k hk
  have E:=(mem_filter.mp hk).2
  rw [mem_union]
  by_cases q:f i k=f i j
  · exact Or.inl (mem_filter.mpr ⟨mem_univ _,E,q⟩)
  have ne:k≠j:=fun t=>q (by rw [t])
  have w:=(sub_ne_zero.mpr ne)
  have h:=(div_ne_zero (sub_ne_zero.mpr q) w)
  rcases signs _ _ nz h with t|t
  · exact Or.inr (mem_filter.mpr ⟨mem_univ _,ne,E,(sub_eq_iff_eq_add'.mp ((div_eq_iff w).mp t))⟩)
  have b:k∈along e f i j (-r):=
    mem_filter.mpr ⟨mem_univ _,ne,E,(sub_eq_iff_eq_add'.mp ((div_eq_iff w).mp t))⟩
  have:=card_pos.mpr ⟨_,b⟩;omega

theorem convert (nz:r≠0) (hot:9<pre (-r)) (lots:27≤R) (extra:pre r=0→27<R) :
    Bounds e f r (pre r) R:=by
  have fix (i j:K) (h:0<pressure e r (pre r) i (e i j)):g i j=0:=by
    apply locked L
    intro t ht
    rcases signs _ _ nz ht with rfl|rfl
    · exact h
    omega
  refine ⟨nz,lots,extra,?_,?_,?_⟩
  · intro i j _
    have G:=count L nz hot i j
    have H:=L.third i j r nz
    unfold pressure;omega
  · intro i j
    have H:=L.fourth i j
    split
    next h=>
      unfold spent at H
      rwa [ite_eq_left (fix i j h)] at H
    omega
  · exact fun i j h=>L.holes i j (fix i j h)

theorem paints (nz:r≠0) (hot:9<pre (-r)) (lots:27≤R) (extra:pre r=0→27<R)
    (v:K) : ∃i j,e i j=v:=covers (convert L nz hot lots extra) v

#print axioms paints

end Torus.Pencil.Fuse
