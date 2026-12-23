import TorusFiveCoreScarcity
namespace Torus.Stack
open Finset Pencil Distribution
open scoped Classical
variable {a b d m n p q r P : ℕ} {l:List ℕ} {s:Finset ℕ}


variable {k:ℕ}


variable {k R:ℕ}
theorem sharp_growth (ord:Ordered l) (sp:Spaced 1 l) (base:∀ q∈l,R≤q) (many:k+1≤l.length) :
    (2*R)^(2^k) ≤ 2*l.prod := by
  induction k generalizing l with
  | zero =>
    cases l with
    | nil => simp at many
    | cons q l =>
      have u: R≤q:=base q List.mem_cons_self
      rw [Ordered] at ord
      have pos:=ord.2.2.2.pos
      simpa only [pow_zero,pow_one,List.prod_cons] using
        Nat.mul_le_mul_left 2 (u.trans (Nat.le_mul_of_pos_right _ pos))
  | succ k ih =>
    cases l with
    | nil=>simp at many
    | cons q l =>
      rw [Spaced,one_mul] at sp
      rw [List.length_cons] at many
      rw [Ordered] at ord
      have prev:=ih ord.2.2.2 sp.1 (fun t h=>base t (List.mem_cons_of_mem q h)) (by omega)
      rw [pow_succ 2 k,pow_mul,List.prod_cons]
      exact (Nat.pow_le_pow_left prev 2).trans (by nlinarith [Nat.mul_le_mul_right (2*l.prod) sp.2])

theorem limited (hm:1<m) (hn:0<n) (h:tau m n=2*m) (hp:2≤P)
    (hc:∀p∈s,p∈tight m n P ∧ R≤p) (cut:P^2<(2*R)^(2^k)) : s.card≤k := by
  obtain ⟨t,eq⟩:=required (by omega) hn h
  obtain ⟨l,o,g,e,_⟩:=selected (s:=s) hm hn h eq
    (fun p u=>clean (by omega) hn eq (hc p u).1)
  have bound:=o.bounded g hp (fun p j=>
    (mem_filter.mp (mem_filter.mp (hc p ((e p).mp j)).1).1).2.2)
  by_contra! no
  rw [←o.length e] at no
  exact cut.not_ge ((sharp_growth o g (fun q u=>(hc q ((e q).mp u)).2) no).trans bound)

theorem million (hm:1<m) (hn:0<n) (h:tau m n=2*m) :
    (tight m n 1000000).card≤3 :=
  limited hm hn h (by decide:2≤1000000) (R:=43)
    (fun _ x=>⟨x,(mem_filter.mp (mem_filter.mp x).1).2.1⟩) (by decide)

theorem period_full (hm:1<m) (per:SetPeriod m n) : tau m n=2*m := by
  have H:=first_least hm
  have v:tau m (firstFull m)=2*m := le_antisymm (tau_bound _ _) ((tau_isGreatest hm H.1.1).2 H.1.2)
  have z:=mono_height hm H.1.1 (first_dvd hm per)
  rw [v] at z
  exact le_antisymm (tau_bound _ _) z

theorem million_period (hm:1<m) (per:SetPeriod m n) :
    (tight m n 1000000).card≤3 :=
  million hm ((setPeriod_iff hm).mp per).1 (period_full hm per)

#print axioms limited
#print axioms million
#print axioms million_period
end Torus.Stack
