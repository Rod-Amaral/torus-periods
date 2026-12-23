import TorusFiveCoreLower
namespace Torus.Stack
open Finset Pencil Distribution
open scoped Classical
variable {a b d m n p q r P : ℕ} {l:List ℕ} {s:Finset ℕ}


variable {k:ℕ}


variable {k:ℕ}

theorem Ordered.length (ord:Ordered l) (e:∀p,p∈l ↔ p∈s) : l.length=s.card := by
  induction l generalizing s with
  | nil =>
    have : s=∅:=eq_empty_of_forall_notMem (fun p h=>by simpa using (e p).mpr h)
    simp [this]
  | cons p l ih =>
    rw [Ordered] at ord
    have d:p∈s:=(e p).mp List.mem_cons_self
    have f (q:ℕ):q∈l ↔ q∈s.erase p := by
      rw [mem_erase,←e,List.mem_cons]
      exact ⟨fun u=>⟨(ord.2.2.1 q u).ne,Or.inr u⟩,fun w=>w.2.resolve_left w.1⟩
    rw [List.length_cons,ih ord.2.2.2 f,card_erase_add_one d]

theorem Spaced.growth (sp:Spaced 1 l) : 2^(2^l.length) ≤ 2*l.prod := by
  induction l with
  | nil=>simp
  | cons p l ih =>
    rw [Spaced,one_mul] at sp
    rw [List.length_cons,pow_succ 2, pow_mul,List.prod_cons]
    calc
      _ ≤ (2*l.prod)^2 := Nat.pow_le_pow_left (ih sp.1) _
      _ ≤ 2*(p*l.prod) := by nlinarith [Nat.mul_le_mul_right (2*l.prod) sp.2]

def tight (m n P:ℕ) := (primesTo m P).filter (fun p=>n.factorization p≤2*m.factorization p)

theorem clean (hm:0<m) (hn:0<n) (eq:2*n=m^2*k) (t:p∈tight m n P) :
    p∈m.primeFactors ∧ 43≤p ∧ ¬p∣k := by
  obtain ⟨g,f⟩:=mem_filter.mp t
  obtain ⟨u,v,_⟩:=mem_filter.mp g
  have hp:=(Nat.mem_primeFactors.mp u).1
  refine ⟨u,v,?_⟩
  intro d
  have hk:0<k:=Nat.pos_of_mul_pos_left (show 0<m^2*k by rw [←eq];positivity)
  have he:=congrArg (fun t:ℕ=>t.factorization p) eq
  have ne:¬p∣2:=fun c=>by have:=Nat.le_of_dvd (by decide:0<2) c;omega
  have :=hp.factorization_pos_of_dvd hk.ne' d
  simp only [Nat.factorization_mul (by decide:2≠0) hn.ne',Nat.factorization_mul
    (pow_ne_zero 2 hm.ne') hk.ne',Nat.factorization_pow,add_apply,smul_apply,smul_eq_mul,
    Nat.factorization_eq_zero_of_not_dvd ne] at he
  omega

theorem scarcity (hm:1<m) (hn:0<n) (h:tau m n=2*m) (hp:2≤P) :
    2^(2^(tight m n P).card) ≤ 2*(∏p∈tight m n P,p) ∧
    2*(∏p∈tight m n P,p) ≤ P^2 := by
  obtain ⟨k,eq⟩:=required (by omega) hn h
  obtain ⟨l,o,g,e,t⟩:=selected (s:=tight m n P) hm hn h eq
    (fun _ u=>clean (by omega) hn eq u)
  rw [←t,←o.length e]
  exact ⟨g.growth,o.bounded g hp (fun p j=>
    (mem_filter.mp (mem_filter.mp ((e p).mp j)).1).2.2)⟩

#print axioms scarcity
end Torus.Stack
