-- an uncorrelated subquery runs once, when first reached (sqlite's OP_Once), wherever it is: CASE, aggregate and window arguments, FILTER, PARTITION BY, COALESCE-style functions, other FROM items' ON
CREATE TABLE t(a INTEGER PRIMARY KEY, b INTEGER, c TEXT); INSERT INTO t VALUES(1,10,'x'),(2,20,'y'),(3,30,'z'),(4,40,'x');
CREATE TABLE u(k INTEGER PRIMARY KEY, v INTEGER); INSERT INTO u VALUES(1,2),(2,3),(3,1);
CREATE TABLE e(x INTEGER);
-- CASE: a branch taken, one never taken whose subquery would fail, the base, and IN and EXISTS in a branch
SELECT a, CASE WHEN a > 2 THEN (SELECT max(v) FROM u) ELSE 0 END FROM t ORDER BY a;
SELECT a, CASE WHEN a > 100 THEN (SELECT abs(-9223372036854775808)) ELSE 'no' END FROM t ORDER BY a;
SELECT a, CASE (SELECT min(k) FROM u) WHEN a THEN 'first' ELSE 'other' END FROM t ORDER BY a;
SELECT a, CASE WHEN a IN (SELECT v FROM u) THEN 'in' WHEN EXISTS (SELECT 1 FROM u WHERE v > 2) THEN 'ex' END FROM t ORDER BY a;
SELECT a, CASE WHEN a > 3 THEN a NOT IN (SELECT v FROM u WHERE v IS NOT NULL) END FROM t ORDER BY a;
-- aggregate arguments and FILTER
SELECT count(CASE WHEN a > 0 THEN (SELECT max(b) FROM t) END), count((SELECT max(b) FROM t)), sum(a * (SELECT count(*) FROM u)) FROM t;
SELECT c, sum(b) FILTER (WHERE b > (SELECT min(b) FROM t)), group_concat(a IN (SELECT v FROM u)) FROM t GROUP BY c ORDER BY c;
SELECT c, max(CASE WHEN EXISTS (SELECT 1 FROM u WHERE v = t.a) THEN (SELECT max(v) FROM u) END) FROM t GROUP BY c ORDER BY c;
-- no row reaches the aggregate or window function: its subquery never runs
SELECT count((SELECT abs(-9223372036854775808))) FROM e;
SELECT max(x) FILTER (WHERE (SELECT abs(-9223372036854775808))) FROM e;
SELECT x, sum(x + (SELECT abs(-9223372036854775808))) OVER () FROM e;
SELECT count(CASE WHEN a > 100 THEN (SELECT abs(-9223372036854775808)) END) FROM t;
SELECT x FROM e WHERE x IN (SELECT abs(-9223372036854775808));
-- window function arguments, FILTER, PARTITION BY and ORDER BY
SELECT a, sum(b + (SELECT max(v) FROM u)) OVER (ORDER BY a), rank() OVER (PARTITION BY b > (SELECT avg(b) FROM t) ORDER BY a * (SELECT -1)) FROM t ORDER BY a;
SELECT a, count(*) FILTER (WHERE a IN (SELECT v FROM u)) OVER (ORDER BY a) FROM t ORDER BY a;
-- COALESCE-style functions
SELECT a, coalesce(nullif(a, 2), (SELECT max(v) FROM u)), iif(a > 3, (SELECT count(*) FROM u), -1), ifnull(NULL, (SELECT min(v) FROM u)) FROM t ORDER BY a;
-- a FROM subquery's ON, a correlated IN's operand, a row IN
SELECT t.a, s.v FROM t LEFT JOIN (SELECT k, v FROM u ORDER BY k LIMIT 10) AS s ON s.k = t.a AND s.v > (SELECT min(v) FROM u) ORDER BY t.a;
SELECT a FROM t WHERE (a + (SELECT 0)) IN (SELECT v FROM u WHERE k <= t.a) ORDER BY a;
SELECT a FROM t WHERE ((SELECT 1), a) IN (SELECT 1, v FROM u) ORDER BY a;
-- a subquery reached once that fails: the statement fails once
SELECT a, CASE WHEN a = 3 THEN (SELECT abs(-9223372036854775808)) END FROM t ORDER BY b DESC;
SELECT sum(CASE WHEN a = 3 THEN (SELECT abs(-9223372036854775808)) END) FROM t;
SELECT 'after';
